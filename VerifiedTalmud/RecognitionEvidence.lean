import VerifiedTalmud.Catalog

namespace Talmud.RecognitionEvidence
open Catalog

/- SOURCE: Chullin 95b:17–19.
MODELING: Test hypothetical rules of recognition against the reported approvals. Use two of the three cases and leave policies on unobserved inputs open. Visual recognition here is that of the particular claimant. -/

def fits (judge : Person) (test : Bool → Bool → Prop) :=
  (judge = «rav-huna» ∨ judge = «rav-chisda») ∧ test false true

theorem markRequired (f : Bool → Bool → Prop) (h : fits «rav-huna» f) :
    ¬ (∀ m v, f m v → m = true) := by
  intro k
  exact Bool.false_ne_true (k _ _ h.2)

theorem inconclusive :
    ∃ f g : Bool → Bool → Prop,
      fits «rav-huna» f ∧ fits «rav-chisda» f ∧
      fits «rav-huna» g ∧ fits «rav-chisda» g ∧ f true false ∧ ¬ g true false := by
  exact ⟨fun m v => m = true ∨ v = true, fun _ v => v = true,by simp [fits]⟩

theorem necessity (f : Bool → Bool → Prop) (h : fits «rav-chisda» f)
    (reject : ¬f false false) :
    ∀ v, f false v ↔ v = true := by
  intro v
  cases v <;> simp [reject,h.2]

end Talmud.RecognitionEvidence
