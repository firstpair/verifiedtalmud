import VerifiedTalmud.Catalog
/-! 16a:3–4. The latter clause holds him liable once for each offering. The flags mark a tanna who holds that the ruling was accepted and one who holds that it was not. -/
namespace Talmud.FiveOfferingsOneLapse
open Catalog

def paragraph3 : List String := ["אלא", "אדרבה", "מסיפא", "דקתני", "מה'", "זבחים", "אפילו", "בהעלם", "אחת", "חייב", "על", "כל", "אחת", "ואחת", "ש\"מ", "לא", "קיבלה", "מיניה"]
def paragraph4 : List String := ["ואלא", "מאי", "אית", "למימר", "תנאי", "היא", "דאיכא", "תנא", "דקיבלה", "ואיכא", "תנא", "דלא", "קיבלה"]

def words : List String := paragraph3 ++ paragraph4
abbrev disputed (accepts rejects : Bool) := accepts && rejects

theorem textualCase (k : Nat) :
    ((words.drop 7).take 7 = ["בהעלם", "אחת", "חייב", "על", "כל", "אחת", "ואחת"]) ∧
    (k = 5 → k * 1 = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a r : Bool) :
    ((words.drop 24).take 7 = ["דאיכא", "תנא", "דקיבלה", "ואיכא", "תנא", "דלא", "קיבלה"]) ∧
    (disputed a r = true ↔ a = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.FiveOfferingsOneLapse
