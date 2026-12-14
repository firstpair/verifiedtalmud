import VerifiedTalmud.Catalog
/-! 71a:14–15. The first flag marks the meat and the second his view, in which the meat is disqualified at midnight and the parts last until morning. The first flag marks that the tanna needs the word “first” for the meat; the second that Rav Kahana needs it for the sacrificial parts. Rav Kahana is not linked, since the catalog lists several of that name. -/
namespace Talmud.MeatAndSacrificialPartsUntilMorning
open Catalog

def paragraph14 : List String := ["אמר", "ליה", "אביי", "אלמה", "לא", "והרי", "פסח", "לרבי", "אלעזר", "בן", "עזריה", "דבשר", "איפסיל", "ליה", "מחצות", "ואמורין", "עד", "צפרא"]
def paragraph15 : List String := ["אמר", "רבא", "רב", "יוסף", "הכי", "קא", "קשיא", "ליה", "מי", "איכא", "מידי", "דאלו", "תנא", "לבשר", "לא", "בעי", "ראשית", "ורב", "כהנא", "לאימורין", "בעי", "ראשית"]

def words : List String := paragraph14 ++ paragraph15
abbrev sameDeadline (isMeat azaryaView : Bool) := !(isMeat && azaryaView)
abbrev anomaly (tannaNeedsForMeat kahanaNeedsForParts : Bool) := !tannaNeedsForMeat && kahanaNeedsForParts

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 4 = ["אמר", "ליה", "אביי", "אלמה"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 7).take 4 = ["לרבי", "אלעזר", "בן", "עזריה"]) else
  if p = «rava» then decide ((words.drop 18).take 4 = ["אמר", "רבא", "רב", "יוסף"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 19).take 4 = ["רבא", "רב", "יוסף", "הכי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 11).take 7 = ["דבשר", "איפסיל", "ליה", "מחצות", "ואמורין", "עד", "צפרא"]) ∧
    (sameDeadline true a = !a ∧ sameDeadline false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (k : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 26).take 9 = ["מי", "איכא", "מידי", "דאלו", "תנא", "לבשר", "לא", "בעי", "ראשית"]) ∧
    (anomaly false k = k ∧ anomaly true k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.MeatAndSacrificialPartsUntilMorning
