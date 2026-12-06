#!/usr/bin/env python3
"""Batching checks for the Tau Ceti cache fetch script."""
import importlib.util
from pathlib import Path
import unittest
from unittest import mock

SCRIPT = Path(__file__).resolve().parents[1] / "tauceti-cache-get.py"
spec = importlib.util.spec_from_file_location("tauceti_cache_get", SCRIPT)
cache = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cache)


class TaucetiCacheGet(unittest.TestCase):
    def setUp(self):
        self.modules = [f"TauCeti.Module{i}" for i in range(120)]

    def test_batches_modules_by_fifty(self):
        with (mock.patch.object(cache, "check_trusted_files"),
              mock.patch.object(cache, "check_mathlib_pin"),
              mock.patch.object(cache, "imported_modules", return_value=self.modules),
              mock.patch.object(cache, "run_lake", return_value=0) as run_lake):
            self.assertEqual(cache.main(), 0)

        builds = [call.args[0] for call in run_lake.call_args_list
                  if call.args[0][:1] == ["build"]]
        self.assertEqual([len(build) - 1 for build in builds], [50, 50, 20])

    def test_stops_at_first_batch_error(self):
        with (mock.patch.object(cache, "check_trusted_files"),
              mock.patch.object(cache, "check_mathlib_pin"),
              mock.patch.object(cache, "imported_modules", return_value=self.modules),
              mock.patch.object(cache, "run_lake", side_effect=[0, 0, 7]) as run_lake):
            self.assertEqual(cache.main(), 7)

        builds = [call.args[0] for call in run_lake.call_args_list
                  if call.args[0][:1] == ["build"]]
        self.assertEqual([len(build) - 1 for build in builds], [50, 50])


if __name__ == "__main__":
    unittest.main()
