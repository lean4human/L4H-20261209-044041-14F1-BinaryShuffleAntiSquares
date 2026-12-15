import Target
import LeanProofs.Shuffle

private theorem shuffle_from_flags (word sides : List Bool)
    (hlen : sides.length = word.length) :
    Shuffle (BinaryShuffleAntiSquare.subword word sides false)
      (BinaryShuffleAntiSquare.subword word sides true) word := by
  induction word generalizing sides with
  | nil => simp at hlen; subst sides; exact Shuffle.nil
  | cons letter word ih =>
      cases sides with
      | nil => simp at hlen
      | cons side sides =>
          have ht : sides.length = word.length := Nat.succ.inj hlen
          cases side
          · simpa [BinaryShuffleAntiSquare.subword] using Shuffle.left (a := letter) (ih sides ht)
          · simpa [BinaryShuffleAntiSquare.subword] using Shuffle.right (a := letter) (ih sides ht)

theorem frozen_square_implies_interleaving (word : List Bool)
    (h : BinaryShuffleAntiSquare.IsShuffleSquare word) : IsShuffleSquare word := by
  obtain ⟨sides, hlen, heq⟩ := h
  have hs := shuffle_from_flags word sides hlen
  rw [← heq] at hs
  exact ⟨_, hs⟩

private theorem flags_from_shuffle {u v word : List Bool} (h : Shuffle u v word) :
    ∃ sides : List Bool, sides.length = word.length ∧
      BinaryShuffleAntiSquare.subword word sides false = u ∧
      BinaryShuffleAntiSquare.subword word sides true = v := by
  induction h with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | @left letter _ _ _ _ ih =>
      obtain ⟨sides, hlen, hu, hv⟩ := ih
      exact ⟨false :: sides, by simp [hlen], by simpa [BinaryShuffleAntiSquare.subword] using congrArg (List.cons letter) hu,
        by simpa [BinaryShuffleAntiSquare.subword] using hv⟩
  | @right letter _ _ _ _ ih =>
      obtain ⟨sides, hlen, hu, hv⟩ := ih
      exact ⟨true :: sides, by simp [hlen], by simpa [BinaryShuffleAntiSquare.subword] using hu,
        by simpa [BinaryShuffleAntiSquare.subword] using congrArg (List.cons letter) hv⟩

theorem frozen_square_iff_interleaving (word : List Bool) :
    BinaryShuffleAntiSquare.IsShuffleSquare word ↔ IsShuffleSquare word := by
  refine ⟨frozen_square_implies_interleaving word, ?_⟩
  rintro ⟨u, h⟩
  obtain ⟨sides, hlen, hfalse, htrue⟩ := flags_from_shuffle h
  exact ⟨sides, hlen, hfalse.trans htrue.symm⟩
