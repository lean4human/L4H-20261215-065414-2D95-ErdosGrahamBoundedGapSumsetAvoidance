import Target
import Erdos1112Proof.Short.Main

/-
Erdős and Graham posed the question in Old and new problems and results in
combinatorial number theory, printed page 18 of the 1980 monograph.
Bloom's index credits Bollobás, Hegyvári and Jin with the three-summand case.

Johan Land proved the general obstruction and formalized it in Lean.
See Erdos1112.erdos_1112_strong_nonexistence and its underlying theorem
Erdos1112.Proof.Short.strong_nonexistence at the following revision.
https://github.com/beetree/math_erdos_1112/tree/531f06c6f8d4b432f1cffd43a52f6afcc17d4072
The bundled proof modules are adapted from that revision under Apache-2.0.
The upstream NOTICE is reproduced in Modules/Erdos1112.lean.
This file applies the obstruction to the frozen proposition.
-/

open scoped BigOperators

private theorem fold_sumset_eq (k : ℕ) (a : ℕ → ℕ) :
    erdosGrahamFoldSumset k a = Erdos1112.kFoldSumset k a := rfl

private theorem bounded_gap_counterexample (k : ℕ) (hk : 3 ≤ k) :
    ∃ B : ℕ → ℕ, 5 ≤ B 0 ∧ StrictMono B ∧ (∀ i, 2 * B i ≤ B (i + 1)) ∧
      ∀ a : ℕ → ℕ, 0 < a 0 →
        (∀ i, a i + 2 ≤ a (i + 1) ∧ a (i + 1) ≤ a i + 3) →
        (erdosGrahamFoldSumset k a ∩ Set.range B).Nonempty := by
  obtain ⟨b, hb, hhit⟩ :=
    Erdos1112.Proof.Short.strong_nonexistence k 2 3 hk (by decide) hk (fun _ => 5)
  let B : ℕ → ℕ := fun i => b (i + 1)
  have hb_pos : 0 < b 0 := hb.1
  have hb_step (i : ℕ) : 5 * b i ≤ b (i + 1) := hb.2.2 i
  have hB_start : 5 ≤ B 0 := by
    change 5 ≤ b 1
    have h : 5 * b 0 ≤ b 1 := by
      simpa only [Nat.zero_add] using hb_step 0
    omega
  have hB_mono : StrictMono B :=
    fun _ _ hij => hb.2.1 (Nat.add_lt_add_right hij 1)
  refine ⟨B, hB_start, hB_mono, ?_, ?_⟩
  · intro i
    change 2 * b (i + 1) ≤ b (i + 1 + 1)
    have h := hb_step (i + 1)
    omega
  · intro a ha0 hgap
    have ha : Erdos1112.HasGapsIn 2 3 a := ⟨ha0, hgap⟩
    have ha_mono : StrictMono a := ha.strictMono (by decide)
    have ha_above (i : ℕ) : i < a i := by
      induction i with
      | zero => exact ha0
      | succ i ih =>
        have h : a i < a (i + 1) := by
          simpa only [Nat.succ_eq_add_one] using ha_mono (Nat.lt_succ_self i)
        change i + 1 < a (i + 1)
        omega
    -- Shift A past the discarded value b 0 so its collision lies in B.
    let aTail : ℕ → ℕ := fun i => a (i + b 0)
    have ha_tail : Erdos1112.HasGapsIn 2 3 aTail := by
      refine ⟨?_, fun i => ?_⟩
      · change 0 < a (0 + b 0)
        rw [Nat.zero_add]
        exact (Nat.zero_le _).trans_lt (ha_above (b 0))
      · change a (i + b 0) + 2 ≤ a (i + 1 + b 0) ∧
          a (i + 1 + b 0) ≤ a (i + b 0) + 3
        rw [Nat.add_right_comm i 1 (b 0)]
        exact hgap (i + b 0)
    obtain ⟨n, hnA, hnb⟩ := Set.not_disjoint_iff_nonempty_inter.mp (hhit aTail ha_tail)
    obtain ⟨f, hn_sum⟩ := hnA
    obtain ⟨i, hi⟩ := hnb
    let j : Fin k := ⟨0, by omega⟩
    have hterm : b 0 < aTail (f j) := by
      change b 0 < a (f j + b 0)
      have h := ha_above (f j + b 0)
      omega
    have hterm_le : aTail (f j) ≤ ∑ t : Fin k, aTail (f t) :=
      Finset.single_le_sum (fun t _ => Nat.zero_le (aTail (f t))) (Finset.mem_univ j)
    have hn_gt : b 0 < n := by
      rw [hn_sum]
      exact hterm.trans_le hterm_le
    refine ⟨n, ?_, ?_⟩
    · rw [fold_sumset_eq]
      exact ⟨fun t => f t + b 0, hn_sum⟩
    · cases i with
      | zero => exact (Nat.ne_of_lt hn_gt hi).elim
      | succ i => exact ⟨i, hi⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  have hk : 3 ≤ (3 : ℕ) := le_rfl
  obtain ⟨B, hB0, _, hBstep, hBhit⟩ := bounded_gap_counterexample 3 hk
  obtain ⟨a, ha0, hgap, hdisj⟩ := h 3 hk B hB0 hBstep
  exact Set.not_disjoint_iff_nonempty_inter.mpr (hBhit a ha0 hgap) hdisj
