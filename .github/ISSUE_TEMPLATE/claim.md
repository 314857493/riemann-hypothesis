---
name: Claim a task
about: Reserve a curated task from tasks/tasks.tsv before starting work
title: 'Claim T0001'
labels: claim
---
Replace `T0001` in the title with the open task ID you selected from `tasks/tasks.tsv` (run `python3 scripts/tasks.py next`).

Wait for the `claim-granted` label and the bot's `Granted` comment before starting work. Link your pull request to this issue with `Closes #<issue-number>` so the reservation stays active while your PR is open and closes automatically on merge. Close this issue if you stop working on the task.
