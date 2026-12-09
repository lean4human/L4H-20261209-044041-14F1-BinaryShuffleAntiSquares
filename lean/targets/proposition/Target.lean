import Mathlib.Data.List.Defs

/-- Read the positions assigned to the given side in their original order. -/
def BinaryShuffleAntiSquare.subword (word sides : List Bool) (side : Bool) : List Bool :=
  (word.zip sides).filterMap fun (letter, assignedSide) =>
    if assignedSide = side then some letter else none

/-- Partition all positions into two disjoint identical subwords. -/
def BinaryShuffleAntiSquare.IsShuffleSquare (word : List Bool) : Prop :=
  ∃ sides : List Bool,
    sides.length = word.length ∧
      BinaryShuffleAntiSquare.subword word sides false =
        BinaryShuffleAntiSquare.subword word sides true

/-- Each letter occurs an even number of times. -/
def BinaryShuffleAntiSquare.IsEven (word : List Bool) : Prop :=
  ∀ letter : Bool, word.count letter % 2 = 0

/-- Every cut, including the cut giving the original word, fails to make a shuffle square. -/
def BinaryShuffleAntiSquare.IsShuffleAntiSquare (word : List Bool) : Prop :=
  BinaryShuffleAntiSquare.IsEven word ∧
    ∀ prefixWord suffixWord : List Bool,
      word = prefixWord ++ suffixWord →
        ¬ BinaryShuffleAntiSquare.IsShuffleSquare (suffixWord ++ prefixWord)

/-- Grytczuk, Pawlik and Pleszczyński, Conjecture 1. -/
def wishpool_target_prop : Prop :=
  ∀ n : Nat, 12 ≤ n → ∃ word : List Bool,
    word.length = 2 * n ∧ BinaryShuffleAntiSquare.IsShuffleAntiSquare word
