import VerifiedTalmud.Catalog

namespace Talmud.CongealedMeasures
open Catalog

/- SOURCE: Shabbat 77a:4.
MODELING: Formalize Yosef’s comparison conditionally on the conversion preserving thresholds, without assuming every liquid has the same reduction ratio. -/

def conversion (p : Person) (liquid : Nat) (solid : Nat) (quarter : Nat) (olive : Nat) := p=«rav-yosef-b-chiyya» ∧ (liquid≥quarter ↔ solid≥olive)

def dryTest (p : Person) (solid : Nat) (olive : Nat) := p=«rabbi-natan-habavli» ∧ solid≥olive

theorem transportOfACutoff (liquid : Nat) (solid : Nat) (quarter : Nat) (olive : Nat) : conversion «rav-yosef-b-chiyya» liquid solid quarter olive → (dryTest «rabbi-natan-habavli» solid olive ↔ liquid≥quarter) := by
  unfold conversion dryTest at *
  grind

theorem noExactRatio (quarter : Nat) (olive : Nat) : conversion «rav-yosef-b-chiyya» quarter olive quarter olive ∧ conversion «rav-yosef-b-chiyya» quarter (olive+1) quarter olive ∧ dryTest «rabbi-natan-habavli» (olive+1) olive := by
  unfold conversion dryTest at *
  grind

end Talmud.CongealedMeasures
