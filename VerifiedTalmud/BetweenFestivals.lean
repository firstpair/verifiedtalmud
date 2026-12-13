import VerifiedTalmud.Catalog
/-! 49b:11. CALENDAR Count the ten days for an individual inclusively from the first of Tishrei. -/
namespace Talmud.BetweenFestivals
open Catalog

def window (via source : Person) (day : Nat) := via = «rav-nachman-b-yaakov» ∧ source = «rabbah-b-avuha» ∧ 1 ≤ day ∧ day ≤ 10

theorem symmetry (d : Nat) : window «rav-nachman-b-yaakov» «rabbah-b-avuha» d ↔ window «rav-nachman-b-yaakov» «rabbah-b-avuha» (11-d) := by
  simp [window]; omega

theorem strictInterior (d : Nat) :
    (window «rav-nachman-b-yaakov» «rabbah-b-avuha» d ∧ d ≠ 1 ∧ d ≠ 10) ↔ 2 ≤ d ∧ d ≤ 9 := by
  simp [window]; omega

end Talmud.BetweenFestivals
