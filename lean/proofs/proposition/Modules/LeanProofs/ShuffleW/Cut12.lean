/-
Source: Vamshi Jandhyala, Shuffle anti-squares of every even length from 24.
Git revision: 4e75e72e1fa8f92ce13e06dc70106348ecdea411

MIT License

Copyright (c) 2026 Vamshi Jandhyala

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import LeanProofs.ShuffleW.Defs
import Lean4Human.ShuffleRunCount

private theorem cut12_toU {k x y r0 r1 r2 r3 r4 r5 r6 carried a b c : Nat}
    (hcut : 0 = x + y) (hfirst : r0 + carried = y + (k + 5))
    (hsplit : a + b = 2) (hclose : r1 = 0 + a) (hcarry : c = carried + b)
    (hrest : ZS 0 c [0, 0, 0, k + 4, 0, 0, 1, 0, 0, 0, x] [r2, r3, r4, r5, r6] [r0, r1, r2, r3, r4, r5, r6]) : False := by
  simp only [Nat.add_eq_zero_iff, Nat.zero_add, Nat.add_zero] at *
  try casesm* _ ∧ _
  try subst_vars
  repeat (first | omega | (casesm ZS _ _ _ _ _ <;>
    (try simp only [Nat.add_eq_zero_iff, Nat.zero_add, Nat.add_zero] at *) <;>
    (try casesm* _ ∧ _) <;> (try subst_vars)))

private theorem cut12_toV {k x y r0 r1 r2 r3 r4 r5 r6 carried a b c : Nat}
    (hcut : 0 = x + y) (hfirst : r0 + carried = y + (k + 5))
    (hsplit : a + b = 2) (hclose : r0 = carried + b) (hcarry : c = 0 + a)
    (hrest : ZS c 0 [0, 0, 0, k + 4, 0, 0, 1, 0, 0, 0, x] [r1, r2, r3, r4, r5, r6] [r1, r2, r3, r4, r5, r6]) : False := by
  simp only [Nat.add_eq_zero_iff, Nat.zero_add, Nat.add_zero] at *
  try casesm* _ ∧ _
  try subst_vars
  repeat (first | omega | (casesm ZS _ _ _ _ _ <;>
    (try simp only [Nat.add_eq_zero_iff, Nat.zero_add, Nat.add_zero] at *) <;>
    (try casesm* _ ∧ _) <;> (try subst_vars)))

/-- Rotations of `W k` whose cut lies in zero run 12. -/
theorem W_cut12 (k : Nat) (p s : List Bool) (h : p ++ s = W k)
    (hlen : (zruns p).length = 13) : ¬ IsShuffleSquare (s ++ p) := by
  intro hsq
  obtain ⟨R, hR⟩ := hsq.zs
  obtain ⟨P, x, y, S, hp, hs, hps⟩ := zruns_append p s
  rw [hp, List.length_append, List.length_singleton] at hlen
  rw [h, W, zruns_ofGaps] at hps
  rw [zruns_append_glue, hs, hp] at hR
  rcases P with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | ⟨p9, _ | ⟨p10, _ | ⟨p11, _ | ⟨p12, P⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen <;> (try omega) <;>
    simp only [List.nil_append, List.cons_append, List.cons.injEq, List.nil_eq,
      List.append_eq_nil_iff, reduceCtorEq, and_false, false_and] at hps <;>
    casesm* _ ∧ _ <;> subst_vars <;>
    simp only [glue, List.cons_append, List.nil_append] at hR
  have hRlen : R.length = 7 := by
    have hlen := hR.length_add
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  rcases R with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | ⟨r7, R⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hRlen <;> (try omega)
  obtain ⟨carried, hfirst, htail⟩ := hR.first_to_left
  clear hR
  try simp only [Nat.zero_add] at htail
  cases htail with
  | toU hsum hclose hcarry hrest => exact cut12_toU (by assumption) hfirst hsum hclose hcarry hrest
  | toV hsum hclose hcarry hrest => exact cut12_toV (by assumption) hfirst hsum hclose hcarry hrest
