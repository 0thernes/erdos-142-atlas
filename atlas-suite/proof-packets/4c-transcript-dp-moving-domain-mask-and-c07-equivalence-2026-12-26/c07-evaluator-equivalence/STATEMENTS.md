# Actual C07 exact evaluator equivalence (interim source receipt)

The actual row gain/upper functions agree with exact positive-denominator integer fraction values for each Fin 16384 × Bool state. The final evaluator checks agree with the previously bound computational interface. Three actual 256-row block tests were locally compiled; this is not all 32,768 comparisons and does not discharge hRows. No fresh full replay, no accepted global coefficient. Source W/W9 arrays and other private proof dependencies are not distributed. The following exact declaration headers and local hash-bound named axiom reports are provided for audit navigation, not independent formal replay.

```lean
theorem gain_val (k : Fin 16384) (cl : Bool) :
    val (C07FractionFast.gain k.val cl)=rowGain (rowDummy k cl)

theorem upper_val (k : Fin 16384) (cl : Bool) :
    val (C07FractionCheck.upper k.val cl)=rowUpper (rowDummy k cl)

theorem check_eq (i : Nat) (c : C07NewRateCore.Row) : C07FractionFinal.checkPair i c=C07FractionFast.checkPair i c

theorem block12 : (List.zipWith C07FractionFinal.checkPair (List.range' 3072 256) C07NewRateRows0.block12.toList).all id=true

theorem block13 : (List.zipWith C07FractionFinal.checkPair (List.range' 3328 256) C07NewRateRows0.block13.toList).all id=true

theorem block4_0 : (List.zipWith C07FractionFinal.checkPair (List.range' 16384 256) C07NewRateRows4.block0.toList).all id=true
```

See local-receipts.json for all verified local modules. The underlying source files, raw logs and olean dependencies are not included.
