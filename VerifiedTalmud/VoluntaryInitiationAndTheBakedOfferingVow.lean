import VerifiedTalmud.Catalog
/-! 63a:15. For the opening view model only the single-form requirement. Positive equal portions mix loaves and wafers. The baraita makes the initial choice voluntary. For a chosen positive quantity either uniform allocation meets the opening form condition. -/
namespace Talmud.VoluntaryInitiationAndTheBakedOfferingVow
open Catalog

def words : List String := ["הרי", "עלי", "מנחת", "מאפה", "לא", "יביא", "מחצה", "[וכו']:", "תנו", "רבנן", "(ויקרא", "ב,", "ד)", "וכי", "תקריב", "כשתקריב", "לעשות", "דבר", "רשות"]

abbrev conforms123 (loaves wafers : Nat) := 0 < loaves + wafers ∧ (loaves = 0 ∨ wafers = 0)

theorem textualCase (n : Nat) :
    ((words.drop 0).take 7 = ["הרי", "עלי", "מנחת", "מאפה", "לא", "יביא", "מחצה"]) ∧
    (0 < n → ¬ conforms123 n n) := by
  refine ⟨by decide, ?_⟩
  unfold conforms123
  omega

theorem consequence (n : Nat) :
    ((words.drop 13).take 6 = ["וכי", "תקריב", "כשתקריב", "לעשות", "דבר", "רשות"]) ∧
    (0 < n → conforms123 n 0 ∧ conforms123 0 n) := by
  refine ⟨by decide, ?_⟩
  unfold conforms123
  omega

end Talmud.VoluntaryInitiationAndTheBakedOfferingVow
