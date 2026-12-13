import VerifiedTalmud.Catalog
/-! 22a:9–12. Model the five claims of responsibility and the narrator’s preference separately. None of the claims is treated as proof of causation. -/
namespace Talmud.AddaClaims
open Catalog

def claimants : List Person := [«rav-yosef-b-chiyya»,«rav-dimi-of-nehardea»,«abaye»,«rava»,«rav-nahman-b-yitzhak»]
def preferred (p subject : Person) := subject = «rav-adda-b-abba» ∧ p = «rav-nahman-b-yitzhak»

theorem distinct : claimants.Nodup ∧ claimants.length = 5 ∧ «rav-adda-b-abba» ∉ claimants := by
  unfold claimants
  decide

theorem singledOut (p : Person) :
    p ∈ claimants ∧ ¬ preferred p «rav-adda-b-abba» ↔ p ∈ [«rav-yosef-b-chiyya»,«rav-dimi-of-nehardea»,«abaye»,«rava»] := by
  have h : «rav-nahman-b-yitzhak» ∉ [«rav-yosef-b-chiyya»,«rav-dimi-of-nehardea»,«abaye»,«rava»] := by decide
  simp [claimants,preferred] at *
  grind

theorem preferenceOnly (p : Person) (h : preferred p «rav-adda-b-abba») : p ∈ claimants ∧ p ≠ «rav-adda-b-abba» := by
  rw [h.2]
  unfold claimants
  decide

end Talmud.AddaClaims
