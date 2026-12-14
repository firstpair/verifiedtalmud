import VerifiedTalmud.Catalog
/-! 8a:6–7. The first flag marks people who studied halakha, the second that such people are available. Rav Yosef requires those who studied halakha; only if there are none will those who taught Mishna do. Ten who learned halakha; if there are none, he greets passers-by at the crossroads until ten such come. -/
namespace Talmud.ReleasingADreamBan
open Catalog

def paragraph6 : List String := ["אמר", "רב", "יוסף", "נידוהו", "בחלום", "צריך", "י'", "בני", "אדם", "להתיר", "לו", "והוא", "דתנו", "הלכתא", "אבל", "מתנו", "ולא", "תנו", "לא", "ואי", "ליכא", "דתנו", "הלכתא", "אפילו", "מתנו", "ולא", "תנו"]
def paragraph7 : List String := ["ואי", "ליכא", "ליזיל", "וליתב", "אפרשת", "דרכים", "ויהיב", "שלמא", "לבי", "י'", "עד", "דמקלעי", "ליה", "עשרה", "דגמרי", "הלכתא"]

def words : List String := paragraph6 ++ paragraph7
abbrev qualifies (studiedHalakha halakhaScholarsAvailable : Bool) : Bool := studiedHalakha || !halakhaScholarsAvailable
abbrev canRelease (people : Nat) (studied : Bool) : Bool := decide (people ≥ 10) && studied

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יוסף", "נידוהו"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 11).take 8 = ["והוא", "דתנו", "הלכתא", "אבל", "מתנו", "ולא", "תנו", "לא"]) ∧
    (qualifies false a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 37).take 6 = ["עד", "דמקלעי", "ליה", "עשרה", "דגמרי", "הלכתא"]) ∧
    (canRelease 10 true = true ∧ canRelease 9 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReleasingADreamBan
