import VerifiedTalmud.Catalog

namespace Talmud.TimberOnlyAward
open Catalog

/- SOURCE: Sukkah 31a:8–9.
MODELING: Read Nahman's award in the timber case as monetary value only. Compare a hypothetical payment including the independent value of construction, with no assumption about its size. -/

def awardRule (p : Person) (timber : Nat) (award : Nat) := p=«rav-nachman-b-yaakov» ∧ award=timber

theorem differenceFromConstruction (timber : Nat) (construction : Nat) (award : Nat) : awardRule «rav-nachman-b-yaakov» timber award → (award<timber+construction ↔ 0<construction) := by
  unfold awardRule at *
  grind

theorem recoveryFromTotal (timber : Nat) (construction : Nat) (award : Nat) : awardRule «rav-nachman-b-yaakov» timber award → ∀ total, total=timber+construction → total-award=construction := by
  unfold awardRule at *
  grind

end Talmud.TimberOnlyAward
