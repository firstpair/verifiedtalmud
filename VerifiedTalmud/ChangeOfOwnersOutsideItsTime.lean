import VerifiedTalmud.Catalog
/-! 60b:12–13. Both a change of sanctity and a change of owners disqualify the Paschal lamb in its time. The flags mark each change. A change of sanctity is a defect in the offering itself and applies in all four rites, unlike a change of owners. The first flag marks that both disqualify in time; the second a defect in the offering’s body. -/
namespace Talmud.ChangeOfOwnersOutsideItsTime
open Catalog

def paragraph12 : List String := ["אמר", "רב", "פפא", "אמריתא", "לשמעתא", "קמיה", "דרבא", "הואיל", "ושינוי", "קודש", "פוסלו", "בזמנו", "ושינוי", "בעלים", "פוסלו", "בזמנו", "מה", "שינוי", "קודש", "שפוסלו", "בזמנו", "מכשירו", "לאחר", "זמנו", "אף", "שינוי", "בעלים", "שפוסלו", "בזמנו", "מכשירו", "לאחר", "זמנו"]
def paragraph13 : List String := ["ואמר", "לי", "לא", "אם", "אמרת", "בשינוי", "קודש", "שכן", "פסולו", "בגופו", "וישנו", "בארבע", "עבודות"]

def words : List String := paragraph12 ++ paragraph13
abbrev disqualifiedInItsTime (changeOfSanctity changeOfOwners : Bool) := changeOfSanctity || changeOfOwners
abbrev analogyHolds (bothDisqualifyInTime defectInItsBody : Bool) := bothDisqualifyInTime && !defectInItsBody

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 4 = ["אמר", "רב", "פפא", "אמריתא"]) else
  if p = «rava» then decide ((words.drop 5).take 2 = ["קמיה", "דרבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 9 = ["הואיל", "ושינוי", "קודש", "פוסלו", "בזמנו", "ושינוי", "בעלים", "פוסלו", "בזמנו"]) ∧
    (disqualifiedInItsTime s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 6 = ["שכן", "פסולו", "בגופו", "וישנו", "בארבע", "עבודות"]) ∧
    (analogyHolds b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ChangeOfOwnersOutsideItsTime
