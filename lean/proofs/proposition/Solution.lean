import Target
import Lean4Human.ShuffleBridge
import LeanProofs.ShuffleW

/-- Transfer Jandhyala's fixed construction to the admitted position-colouring definition. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  obtain ⟨word, hlen, htrue, hfalse, hcuts⟩ := exists_antiSquare n hn
  refine ⟨word, hlen, ?_, ?_⟩
  · intro letter
    cases letter
    · exact hfalse
    · exact htrue
  · intro prefixWord suffixWord hword hsq
    exact hcuts prefixWord suffixWord hword.symm
      ((frozen_square_iff_interleaving _).mp hsq)
