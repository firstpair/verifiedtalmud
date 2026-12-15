import VerifiedTalmud.Catalog
/-! 22b:16–17. The first flag marks that the original money was found, the second that the replacement money is still unspent. With both he brings one sin offering from the two sums together, and the rest goes to gift offerings. The first flag marks that the animal is blemished, the second that it was not yet sacrificed. With both it is sold, and its value joins the found money for a sin offering. -/
namespace Talmud.PurchasedFromTheseAndThose
open Catalog

def paragraph16 : List String := ["המפריש", "מעות", "לחטאת", "ואבדו", "והפריש", "מעות", "אחרות", "תחתיהן", "ולא", "הספיק", "ליקח", "חטאת", "מהן", "עד", "שנמצאות", "הראשונות", "יביא", "מאלו", "ומאלו", "חטאת", "והשאר", "יפלו", "לנדבה"]
def paragraph17 : List String := ["המפריש", "מעות", "לחטאתו", "ואבדו", "והפריש", "חטאת", "תחתיהן", "לא", "הספיק", "להקריבה", "עד", "שנמצאו", "המעות", "והרי", "חטאת", "בעל", "מום", "תמכר", "ויביא", "מאלו", "ומאלו", "חטאת", "והשאר", "יפלו", "לנדבה"]

def words : List String := paragraph16 ++ paragraph17
abbrev combine (originalFound replacementUnspent : Bool) : Bool := originalFound && replacementUnspent
abbrev sold (blemished unsacrificed : Bool) : Bool := blemished && unsacrificed

theorem textualCase (u : Bool) :
    ((words.drop 16).take 4 = ["יביא", "מאלו", "ומאלו", "חטאת"]) ∧
    (combine true u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (b : Bool) :
    ((words.drop 36).take 5 = ["והרי", "חטאת", "בעל", "מום", "תמכר"]) ∧
    (sold b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PurchasedFromTheseAndThose
