module

public meta import Lean.Data.Json.Elab
public meta import Lean.Elab.Command
public meta import Lib.Cite
public import Mathlib.Init

/-!
# Citations as Literature Links annotations

`exportCitations` writes a
[Literature Links](https://github.com/mathlib-initiative/literature-links) folder: the file
`citations.jsonl` in the folder it is given, with one annotation per line for every citation that
`@[cite]` recorded in the environment, sorted by `id` and then by declaration. Every line is
complete, so the folder has no `_defaults.json`. `scripts/cite/Export.lean` runs it with `Main`
imported.

An annotation says that a declaration formalizes a place of a work.

* `subject` is the work at the cited place. For a BibTeX entry it has the entry as a CSL-JSON
  `citation`, with its DOI as `DOI`, and its arXiv identifier, zbMATH number and MathSciNet number
  in `identifiers`, under `arxiv`, `zbl` and `mr`. Its `uri` is the entry's `url`, else the
  address of its DOI, arXiv identifier, zbMATH number or MathSciNet number; an arXiv identifier
  with a version, such as `2101.00001v2`, then gives the end's `version`, here `v2`. The CSL-JSON
  fields are the BibTeX ones without their braces: LaTeX in them, such as the accent in
  `P\'eriodes`, is kept as it is written. The entry's `edition`, `address` and `note` are the
  item's `edition`, `publisher-place` and `note`, so a note that says which copy of the work
  was read is exported with it.
* The place is the locator. It is the subject's `title`, and its `location` under the profile
  `numberedItem`, whose `label` is the place as the work prints it, such as `Theorem 14`, and
  whose `part` narrows it: a locator that ends with a part, as `Theorem 14 (a)` does, gives both.
* The subject of a citation of a declared source is the entry's address. Its `type` is the
  source's field `type`, which must be one of `endTypes`, and otherwise `html` when the entries
  have addresses of their own and `generic` when they share the source's; in that case the entry
  is a place in the source and gets the `location` above. A source's field `registry` goes in
  `identifiers`.
* `object` is the declaration: its name and module, at the exported commit, `version`, of the
  repository `uri`.
* `relation`, read "the cited place *relation* the declaration", is there only when the citation
  states a form that one of Literature Links' relations says: `exactMatch` for `same`,
  `narrowMatch` for `special case`, `broadMatch` for `generalisation` and `relatedMatch` for
  `substitute`. The forms `equivalent` and `weaker` have none: two equivalent statements need not
  state nearly the same thing, as `closeMatch` would say, and a weaker statement is narrower than
  the cited one where a weaker definition is broader. A citation without a form says that the
  declaration formalizes the place, not how the two stand, so it has no relation.
* `note` is the comment.
* `extensions`, under `citeExtension`, holds what the citation records and Literature Links has
  no field for, under the names of the attribute's fields: `form`, the word; `checked`, who
  compared the declaration with the work at that place; `quote`, the words of the work there, as
  the citation gives them, which need not be the text of the document at `uri` that a Literature
  Links quote selects; and `comparison`, the theorem that compares the declaration with the cited
  form. A citation with none of them has no `extensions`.

The export reads the BibTeX file again and checks every cited entry as `@[cite]` does, writing
nothing if one fails. This catches a change to the file after which Lake did not rebuild a citing
module.
-/

public meta section

open Lean Elab Command Json

namespace Lib.Cite

/-- The Literature Links types of an end: the kind of document that holds it. -/
def endTypes : List String := ["pdf", "latex", "html", "lean", "generic"]

/-- Whether `key` is a valid `identifiers` key: nonempty, and without the whitespace, controls,
bidirectional and zero-width marks excluded by *References* in the Literature Links spec. -/
def isIdentifiersKey (key : String) : Bool :=
  !key.isEmpty && key.all fun c =>
    let n := c.toNat
    !(n ≤ 0x20 || (0x7f ≤ n && n ≤ 0xa0) || n == 0x61c || n == 0x1680 ||
      (0x2000 ≤ n && n ≤ 0x200f) || (0x2028 ≤ n && n ≤ 0x202f) ||
      (0x205f ≤ n && n ≤ 0x206f) || n == 0x3000 || n == 0xfeff || n == 0xfffe || n == 0xffff)

/-- `s`, unless it is empty. -/
def nonempty? (s : String) : Option String := if s.isEmpty then none else some s

/-- The key, in an annotation's `extensions`, of what the citation records and Literature Links
has no field for. -/
def citeExtension : String := "org.leanprover-community.riemann-hypothesis.cite"

/-- The location profile of a numbered place of a work, such as `Theorem 14`. -/
def numberedItem : String := "https://leanmachinelearning.org/LMLExplore/literature/#numbered-item"

/-- The Literature Links relation, read "the cited place *relation* the declaration", that says
what the form `f` says, when there is one. -/
def Form.relation? : Form → Option String
  | .same => some "exactMatch"
  | .specialCase => some "narrowMatch"
  | .generalisation => some "broadMatch"
  | .substitute => some "relatedMatch"
  | .unstated | .equivalent | .weaker => none

/-! ### Places -/

/-- Whether `s` is the part of a numbered place, as `(a)` or `(i), (ii)`: short pieces in
parentheses, separated by commas. -/
def isPart (s : String) : Bool :=
  (s.splitOn ", ").all fun piece =>
    match piece.toList with
    | '(' :: rest => rest.getLast? == some ')' && 2 ≤ rest.length && rest.length ≤ 5 &&
      rest.dropLast.all fun c => c.isAlphanum || c == '.' || c == '\''
    | _ => false

/-- The label and the part of a locator: `Theorem 14` and `(a)` for `Theorem 14 (a)`. A locator
has a part when it ends with one after a number, as here, or after a capital, as in
`Theorem A (ii)`; otherwise the whole of it is the label, as for `Equation (8.2)`. -/
def splitPart (locator : String) : String × Option String :=
  match locator.splitOn " (" with
  | label :: rest@(_ :: _) =>
    let part := "(" ++ " (".intercalate rest
    let number := ((label.splitOn " ").getLast?.getD "").toList
    if isPart part && (number.any Char.isDigit ||
        (!number.isEmpty && number.all fun c => c.isUpper || c == '.')) then (label, some part)
    else (locator, none)
  | _ => (locator, none)

/-- The location of the place `locator` of a work, under the profile `numberedItem`. -/
def placeLocation (locator : String) : Json :=
  let (label, part) := splitPart locator
  Json.mkObj <| [("profile", toJson numberedItem), ("label", toJson label)] ++ opt "part" part

/-! ### CSL-JSON -/

/-- `s` without its braces. -/
def unbrace (s : String) : String := (s.replace "{" "").replace "}" ""

/-- The pieces of `s` between the characters satisfying `sep` outside braces. -/
def splitTop (s : String) (sep : Char → Bool) : List String :=
  let (parts, cur, _) := s.foldl (init := (#[], "", 0)) fun (parts, cur, depth) c =>
    if depth == 0 && sep c then (parts.push cur, "", depth)
    else (parts, cur.push c, if c == '{' then depth + 1 else if c == '}' then depth - 1 else depth)
  (parts.push cur).toList

/-- A CSL-JSON name: `family` and `given` from `Last, First` or `First Last`, else `literal`. -/
def cslName (words : List String) : Json :=
  let name := " ".intercalate words
  let literal := json% { literal : $(unbrace name) }
  let person (family given : String) :=
    let family := squash (unbrace family)
    let given := squash (unbrace given)
    if family.isEmpty || given.isEmpty then literal
    else json% { family : $(family), given : $(given) }
  match splitTop name (· == ','), words.dropLast, words.getLast? with
  | [family, given], _, _ => person family given
  | [_], given@(_ :: _), some family => person family (" ".intercalate given)
  | _, _, _ => literal

/-- The CSL-JSON names of a BibTeX name list: names separated by ` and ` outside braces. -/
def cslNames (names : String) : Array Json :=
  let words := (splitTop (squash names) (· == ' ')).filter (!·.isEmpty)
  ((words.splitOn "and").filter (!·.isEmpty)).toArray.map cslName

/-- The CSL-JSON type of a BibTeX entry type. -/
def cslType : String → String
  | "article" => "article-journal"
  | "book" => "book"
  | "incollection" | "inbook" => "chapter"
  | "inproceedings" => "paper-conference"
  | "phdthesis" | "mastersthesis" => "thesis"
  | "techreport" => "report"
  | _ => "document"

/-- The CSL-JSON variable for the BibTeX field `number` of an entry of type `type`: the issue of
a journal, the number of a book in its series, and otherwise the number of the work itself, such
as that of a report. -/
def cslNumber : String → String
  | "article" => "issue"
  | "book" | "incollection" | "inbook" | "inproceedings" | "proceedings" => "collection-number"
  | _ => "number"

/-- The value of the identifier `name` of the entry, when it has a well-formed one. -/
def BibEntry.identifier? (e : BibEntry) (name : String) : Option String :=
  match e.identifiers with
  | .ok ids => (ids.find? (·.1 == name)).map (·.2)
  | .error _ => none

/-- The CSL-JSON item of a BibTeX entry. -/
def BibEntry.csl (e : BibEntry) : Json :=
  let year := (e.field? "year").map squash |>.filter fun y => !y.isEmpty && y.all Char.isDigit
  (json% { id : $(e.key), type : $(cslType e.type) }).mergeObj <| Json.mkObj <|
    opt "title" ((e.field? "title").map fun t => squash (unbrace t)) ++
    opt "author" ((e.field? "author").map cslNames) ++
    opt "editor" ((e.field? "editor").map cslNames) ++
    opt "container-title" (((e.field? "journal").orElse fun _ => e.field? "booktitle").map
      fun t => squash (unbrace t)) ++
    opt "collection-title" ((e.field? "series").map fun t => squash (unbrace t)) ++
    opt "volume" ((e.field? "volume").map squash) ++
    opt (cslNumber e.type) ((e.field? "number").map squash) ++
    opt "page" ((e.field? "pages").map fun p => (squash p).replace "--" "–") ++
    opt "edition" ((e.field? "edition").map fun t => squash (unbrace t)) ++
    opt "publisher" ((e.field? "publisher").map fun t => squash (unbrace t)) ++
    opt "publisher-place" ((e.field? "address").map fun t => squash (unbrace t)) ++
    opt "note" ((e.field? "note").map fun t => squash (unbrace t)) ++
    opt "issued" (year.map fun y => json% { "date-parts" : [[$(y.toNat!)]] }) ++
    opt "DOI" (e.identifier? "doi") ++
    opt "URL" ((e.field? "url").map squash)

/-- The address of a BibTeX entry, its `url` or else the address of one of its identifiers, and
the version of the work there, when the address is arXiv's and the identifier names one. -/
def BibEntry.address (e : BibEntry) : Option (String × Option String) :=
  let arxiv (id : String) : String × Option String :=
    let bare := String.ofList (dropVersion id.toList)
    (s!"https://arxiv.org/abs/{bare}", nonempty? (id.drop bare.length).toString)
  let plain (uri : String) : String × Option String := (uri, none)
  ((e.field? "url").map (plain <| squash ·)).orElse fun _ =>
  ((e.identifier? "doi").map (plain s!"https://doi.org/{·}")).orElse fun _ =>
  ((e.identifier? "eprint").map arxiv).orElse fun _ =>
  ((e.identifier? "zbl").map (plain s!"https://zbmath.org/?q=an:{·}")).orElse fun _ =>
  (e.identifier? "mrnumber").map (plain s!"https://mathscinet.ams.org/mathscinet-getitem?mr={·}")

/-- The identifiers of a BibTeX entry other than its DOI, which its CSL-JSON item has, under
their Literature Links keys: the arXiv identifier without its version, the zbMATH number and the
MathSciNet number. -/
def BibEntry.otherIdentifiers (e : BibEntry) : Option Json :=
  let ids := opt "arxiv" ((e.identifier? "eprint").map fun id =>
      String.ofList (dropVersion id.toList)) ++
    opt "zbl" (e.identifier? "zbl") ++ opt "mr" (e.identifier? "mrnumber")
  if ids.isEmpty then none else some (Json.mkObj ids)

/-! ### Annotations -/

/-- The type of the entries of `s`: its field `type`, else `html` or, without `{id}`, `generic`. -/
def endType (s : Source) : String :=
  (s.field? "type").getD <| if s.uri.contains "{id}" then "html" else "generic"

/-- The Lean end of an annotation: the declaration `decl` of `module`, at `commit` of `repo`. -/
def leanEnd (decl : String) (module : Name) (repo commit : String) : Json :=
  json% { type : "lean", uri : $(repo), version : $(commit),
    location : { declaration : $(decl), module : $(module.toString) } }

/-- What the citation `c` records and Literature Links has no field for, under the names of the
attribute's fields, if anything. -/
def Citation.extension? (c : Citation) : Option Json :=
  let fields := opt "form" (nonempty? c.form.word) ++ opt "checked" (nonempty? c.checkedBy) ++
    opt "quote" (nonempty? c.quote) ++
    opt "comparison" (if c.comparison.isAnonymous then none
      else some (c.comparison.toString (escape := false)))
  if fields.isEmpty then none else some (Json.mkObj fields)

/-- The `id` and subject end of the citation `c`, given the BibTeX entries `bib`. -/
def subject (bib : Array BibEntry) (c : Citation) : CoreM (String × Json) := do
  match c.source with
  | .source name =>
    let s ← findSource name
    let type := endType s
    unless endTypes.contains type do
      throwError "the field `type` of the source `{name}` is `{type}`, not one of \
        {", ".intercalate endTypes}"
    if let some key := s.field? "registry" then
      unless isIdentifiersKey key do
        throwError "the registry `{key}` of the source `{name}` is not a valid identifiers key"
    let subjectEnd := json% { type : $(type), uri : $(s.entryUri c.id),
      title : $(s!"{s.title} {c.id}") }
    return (s!"{name.toString (escape := false)}:{c.id}", subjectEnd.mergeObj <| Json.mkObj <|
      opt "location" (if s.uri.contains "{id}" then none else some (placeLocation c.id)) ++
      opt "identifiers" ((s.field? "registry").map fun key => Json.mkObj [(key, toJson c.id)]))
  | .bib key =>
    let some e := bib.find? (·.key == key)
      | throwError "the BibTeX file has no entry `{key}`"
    let some (uri, version) := e.address
      | throwError "the entry `{key}` has no `url` and no identifier with an address"
    let subjectEnd := json% { type : $(if uri.toLower.endsWith ".pdf" then "pdf" else "html"),
      uri : $(uri), title : $(c.id), location : $(placeLocation c.id), citation : $(e.csl) }
    return (s!"{key}:{c.id}", subjectEnd.mergeObj <| Json.mkObj <|
      opt "version" version ++ opt "identifiers" e.otherIdentifiers)

/-- The annotations of every citation in the environment, one JSON line each, sorted by `id`, then
by declaration. Every cited BibTeX entry is checked again, as `@[cite]` checks it. -/
def annotations (repo commit : String) : CoreM (Array String) := do
  let env ← getEnv
  let cites := citations env
  let keys := (cites.filterMap fun c => match c.source with
    | .bib key => some key
    | .source _ => none).toList.eraseDups
  let mut errors := #[]
  for key in keys do
    try discard <| citedEntry key catch e => errors := errors.push (← e.toMessageData.toString)
  unless errors.isEmpty do
    throwError "cannot export the citations: {" ".intercalate errors.toList}"
  let bib ← if keys.isEmpty then pure #[] else readBib
  let mut lines := #[]
  for c in cites do
    try
      let (id, subjectEnd) ← subject bib c
      let decl := (privateToUserName c.declName).toString
      let module := match env.getModuleIdxFor? c.declName with
        | some idx => env.allImportedModuleNames[idx.toNat]!
        | none => env.mainModule
      let annotation := (json% { id : $(id), subject : [$(subjectEnd)],
        object : [$(leanEnd decl module repo commit)] }).mergeObj <| Json.mkObj <|
        opt "relation" c.form.relation? ++ opt "note" (nonempty? c.comment) ++
        opt "extensions" (c.extension?.map fun fields => Json.mkObj [(citeExtension, fields)])
      lines := lines.push (id, decl, annotation.compress)
    catch e => errors := errors.push (← e.toMessageData.toString)
  unless errors.isEmpty do
    throwError "cannot export the citations: {"; ".intercalate errors.toList.eraseDups}"
  -- a canonical order, by `id`, then declaration, keeps the published file stable
  let sorted := lines.qsort fun a b =>
    (compare a.1 b.1 |>.then (compare a.2.1 b.2.1) |>.then (compare a.2.2 b.2.2)).isLT
  return sorted.map (·.2.2)

/-- The file of the annotations in the folder that `exportCitations` writes. -/
def citationsFile : String := "citations.jsonl"

/-- Write the annotations of every citation in the environment to the file `citationsFile` of
the folder `out`, one per line, with the Lean ends at `commit` of `repo`. -/
def exportCitations (out : System.FilePath) (repo commit : String) : CoreM Unit := do
  let lines ← annotations repo commit
  IO.FS.createDirAll out
  IO.FS.writeFile (out / citationsFile) (String.join (lines.toList.map (· ++ "\n")))
  logInfo m!"Wrote {lines.size} Literature Links annotations to {out / citationsFile}"

end Lib.Cite
