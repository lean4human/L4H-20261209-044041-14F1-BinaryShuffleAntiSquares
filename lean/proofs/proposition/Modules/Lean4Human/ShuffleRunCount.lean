import LeanProofs.Shuffle

theorem ZS.length_add {cu cv : Nat} {W U V : List Nat} (h : ZS cu cv W U V) :
    U.length + V.length = W.length + 1 := by
  induction h <;> simp_all <;> omega

theorem ZS.swap {cu cv : Nat} {W U V : List Nat} (h : ZS cu cv W U V) :
    ZS cv cu W V U := by
  induction h with
  | last hxy hu hv => exact .last (by omega) hv hu
  | toU hxy hu hc _ ih => exact .toV (by omega) hu hc ih
  | toV hxy hv hc _ ih => exact .toU (by omega) hv hc ih

theorem ZS.first_to_left {e f r : Nat} {W R : List Nat}
    (h : ZS 0 0 (e :: f :: W) (r :: R) (r :: R)) :
    ∃ carried, r + carried = e ∧ ZS 0 carried (f :: W) R (r :: R) := by
  cases h with
  | toU hxy hr hc tail => exact ⟨_, by omega, tail⟩
  | toV hxy hr hc tail => exact ⟨_, by omega, tail.swap⟩
