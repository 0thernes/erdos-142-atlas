# Four-atlas public evidence suite

The shared ledger is the only maintained numerical-status source. Build the four views with `python3 build_suite.py`, then repository-specific standalone views with `python3 build_roles.py`. Run `python3 test_suite.py`. `python3 capture_catalogue.py --check` compares the exact saved source tables and PRs against the current catalogue and exits nonzero on drift; review a new pin before promoting it. The current catalogue snapshot is explicit, not a real-time ranking or independent proof. Never import the restricted local atlas or its private metadata.

[Public suite](https://0thernes.github.io/erdos-142-atlas/atlas-suite/) · [Mathematical Machinery Atlas](machinery.html) · [Unified Obstruction Atlas](obstruction.html) · [ISR Battlespace Atlas](isr.html) · [Triple Crown Atlas](triple.html).
