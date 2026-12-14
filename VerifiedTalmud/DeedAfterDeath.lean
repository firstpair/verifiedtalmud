import VerifiedTalmud.Catalog

namespace Talmud.DeedAfterDeath
open Catalog

/- SOURCE: Gittin 9b:8–9.
MODELING: Test the concern in Abbahu's transmitted report. Compare an exclusively documentary gift with another possible basis without declaring that basis sufficient. -/

def conditionRule (p : Person) (death : Nat) (writing : Nat) (exclusive : Prop) (effective : Prop) := p=«rabbi-abahu» ∧ (exclusive → effective → writing≤death)

theorem excludingTheDeed (death : Nat) (writing : Nat) (exclusive : Prop) (effective : Prop) : conditionRule «rabbi-abahu» death writing exclusive effective → death<writing → effective → ¬exclusive := by
  unfold conditionRule at *
  grind

theorem uncertaintyCost (death : Nat) (writing : Nat) (effective : Prop) : death<writing → ((∀ e : Prop, conditionRule «rabbi-abahu» death writing e effective) ↔ ¬effective) := by
  unfold conditionRule
  intro hdeath
  constructor
  · intro h; have k := h True; grind
  · grind

end Talmud.DeedAfterDeath
