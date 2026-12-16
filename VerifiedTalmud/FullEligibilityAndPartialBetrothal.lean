import VerifiedTalmud.Catalog
/-! 29b:6. Model the proposed resolution for the rival wife. Full initial eligibility includes both levirate marriage and release by ḥalitza. If marriage is unavailable the partial act lacks this force, even if release remains possible. -/
namespace Talmud.FullEligibilityAndPartialBetrothal
open Catalog

def words : List String := ["אלא", "יבמה", "דחזיא", "לכולהו", "חזיא", "למקצתה", "יבמה", "דלא", "חזיא", "לכולהו", "לא", "חזיא", "למקצתה"]

abbrev force311 (marriage release : Bool) := marriage && release

theorem textualCase (m r : Bool) :
    ((words.drop 1).take 5 = ["יבמה", "דחזיא", "לכולהו", "חזיא", "למקצתה"]) ∧
    (force311 m r = true ↔ m = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 6).take 7 = ["יבמה", "דלא", "חזיא", "לכולהו", "לא", "חזיא", "למקצתה"]) ∧
    (force311 false r = false ∧ force311 true true ≠ force311 false r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.FullEligibilityAndPartialBetrothal
