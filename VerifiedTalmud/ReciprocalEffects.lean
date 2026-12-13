import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalEffects
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 7:4:2.
MODELING: Shimon argues for symmetry of disabling and enabling effects for teruma. Compare that constraint with the proposed asymmetry for pregnancy. -/

def reciprocalEffects (p : Person) (disables : Prop) (enables : Prop) := p=«shimon-bar-yochai» ∧ ((disables → enables) ∧ (¬disables → ¬enables))

theorem criterion (disables : Prop) (enables : Prop) : ¬reciprocalEffects «shimon-bar-yochai» disables enables ↔ (disables ↔ ¬enables) := by
  unfold reciprocalEffects at *
  grind

theorem consequence (disables : Prop) : reciprocalEffects «shimon-bar-yochai» disables False ↔ ¬disables := by
  unfold reciprocalEffects at *
  grind

end Talmud.ReciprocalEffects
