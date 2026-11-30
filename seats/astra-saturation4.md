# Four-term saturation in small intervals

AS20 | problem | computer-assisted | accepted

P6 asks how small an inclusion-maximal progression-free set can be. The three-term census in `neon4-dossier/lab/results/saturation_s3_1_65.jsonl` motivates checking another progression length. Here the input is the inclusive range 1 through 20 with progression length four, encoded directly in the script.

For each subset, scan all four-term progressions. A fully occupied progression disqualifies the subset. Each progression missing one site blocks adding that site. A surviving subset is maximal precisely when every unoccupied site is blocked. Once a maximal set of size b is known, all subsets larger than b can be skipped. Resetting the count upon improvement leaves exactly the number attaining the final minimum. Reflections count separately when distinct.

Run `python -B lab/astra_saturation4.py` with Python 3.12. SHA-256 of the script including its inputs is `8C90E25CC5DC1239760F2D2D7A017A648FA9668D9BE99F9524AFF5400284A7C0` in the run checkout. SHA-256 of `lab/astra_saturation4.json` is `CA8C0B9FC3AB9889BC30A9C5C3384EB099A5A707298729153558FC2DD284F81C`.

At lengths 12 through 16 the minimum stays seven while the counts run 26, 25, 14, 6, 2. At lengths 17 through 20 the minimum stays eight and the counts run 70, 26, 10, 3. The JSON supplies one witness per interval. The behavior beyond this census and the asymptotic growth of the saturation minimum remain open questions for this experiment.
