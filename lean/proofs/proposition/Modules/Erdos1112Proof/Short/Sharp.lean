/-
Copyright 2026 Johan Land
Licensed under the Apache License, Version 2.0. The topic LICENSE contains the license text.
Source: https://github.com/beetree/math_erdos_1112/blob/531f06c6f8d4b432f1cffd43a52f6afcc17d4072/lean/Erdos1112Proof/Short/Sharp.lean
Changes for Lean4Human: Placed under the topic's proof helpers.
-/
/- The paper's table-free finite interval lemma, with every branch discharged. -/
import Erdos1112Proof.Short.SharpAssembly
import Erdos1112Proof.Short.EtaOdd

namespace Erdos1112.Proof.Short

/-- SHARP: at most `M-1` alphabet elements yield `M` consecutive subset sums. -/
theorem sharp_all : ∀ M, SharpAt M :=
  sharp_all_of_odd (fun _ _ _ hn hab hbM hcab hcaM hcbM hdense hnodiv =>
    eta_odd hn hab hbM hcab hcaM hcbM hdense hnodiv)

end Erdos1112.Proof.Short
