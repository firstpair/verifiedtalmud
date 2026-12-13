import VerifiedTalmud.Catalog
/-! 7:13:6. NARRATIVE The reporter saw an apparent calf. His father’s conditional criterion does not by itself supply the missing observation. -/
namespace Talmud.GuftaTest
open Catalog

inductive Verdict where | deed | illusion deriving DecidableEq
abbrev test (reporter : Person) (ate : Bool) (v : Verdict) :=
  reporter = «rebbi-hinena-b-hanania» ∧ v = (if ate then .deed else .illusion)

theorem identifiable (a b : Bool) (v : Verdict) (h : test «rebbi-hinena-b-hanania» a v) (k : test «rebbi-hinena-b-hanania» b v) :
    a = b := by
  cases a <;> cases b <;> cases v <;> revert h k <;> decide

theorem undecided : (∀ v, ∃ a, test «rebbi-hinena-b-hanania» a v) ∧ ¬ ∃ v, ∀ a, test «rebbi-hinena-b-hanania» a v := by
  constructor
  · intro v
    cases v
    · exact ⟨true,by decide⟩
    · exact ⟨false,by decide⟩
  · rintro ⟨v,h⟩
    have := identifiable false true v (h _) (h _)
    contradiction

end Talmud.GuftaTest
