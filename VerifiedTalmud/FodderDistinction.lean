import VerifiedTalmud.Catalog

namespace Talmud.FodderDistinction
open Catalog

/- SOURCE: Shabbat 155a:5–6.
MODELING: Use Huna’s interpretations of the three names. Restrict to grain bundles with two or three ties, or cedar bundles. Test untying and spreading separately. -/

def allowed (p : Person) (ties : Nat) (cedar : Prop) := p=«rav-huna» ∧ ¬cedar ∧ (ties=2 ∨ ties=3)

def opening (ties : Nat) (cedar : Prop) := ¬cedar ∧ ties=2

theorem continuationMatters (ties : Nat) (cedar : Prop) : allowed «rav-huna» ties cedar ∧ ¬opening ties cedar ↔ ¬cedar ∧ ties=3 := by
  unfold allowed opening at *
  grind

theorem changingTies (cedar : Prop) : (allowed «rav-huna» 2 cedar ↔ allowed «rav-huna» 3 cedar) ∧ (¬(opening 2 cedar ↔ opening 3 cedar) ↔ ¬cedar) := by
  unfold allowed opening at *
  grind

end Talmud.FodderDistinction
