import VerifiedTalmud.Catalog

namespace Talmud.GleaningAssessment
open Catalog

/- SOURCE: Jerusalem Talmud Peah 5:1:2.
MODELING: Contrast estimation with Yohanan's penalty for stacking over gleanings. Use counts in a common unit. The applicability of the penalty to the further examples remains open. -/

def ruling (p : Person) (ground : Nat) (estimate : Nat) (award : Nat) (penalty : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((penalty ∧ award=ground) ∨ (¬penalty ∧ award=estimate))

theorem identifyingThePenalty (ground : Nat) (estimate : Nat) (award : Nat) (penalty : Prop) : ruling «rabbi-yochanan-b-napacha» ground estimate award penalty → estimate<award → penalty ∧ estimate<ground := by
  unfold ruling at *
  grind

theorem indistinguishableAwards (ground : Nat) (estimate : Nat) (award : Nat) : ruling «rabbi-yochanan-b-napacha» ground estimate award True ∧ ruling «rabbi-yochanan-b-napacha» ground estimate award False ↔ ground=estimate ∧ award=estimate := by
  unfold ruling at *
  grind

end Talmud.GleaningAssessment
