import VerifiedTalmud.Catalog
/-! 49a:1–3. The flags record that she is outside her father’s authority and outside her husband’s. A widow or divorcée is outside both, so the verse must teach something further. The first flag says she once left her father’s authority, the second that her husband is still alive and married to her. Once she left, the father can no longer annul, so if she was widowed on the way her vow stands. -/
namespace Talmud.OnceOutOfTheFathersAuthority
open Catalog

def paragraph1 : List String := ["ואימא", "היכא", "דהדרא", "לבי", "נשא", "הדרא", "למילתא", "קמייתא", "אמר", "רבא", "ההוא", "כבר", "פסקה", "תנא", "דבי", "רבי", "ישמעאל"]
def paragraph2 : List String := ["דתנא", "דבי", "רבי", "ישמעאל", "(במדבר", "ל,", "י)", "ונדר", "אלמנה", "וגרושה", "כל", "אשר", "אסרה", "על", "נפשה", "יקום", "עליה", "מה", "תלמוד", "לומר", "והלא", "מוצאת", "מכלל", "אב", "ומוצאת", "מכלל", "בעל"]
def paragraph3 : List String := ["אלא", "הרי", "שמסר", "האב", "לשלוחי", "הבעל", "או", "שמסרו", "שלוחי", "האב", "לשלוחי", "הבעל", "ונתארמלה", "בדרך", "או", "נתגרשה", "היאך", "אני", "קורא", "בה", "בית", "אביה", "של", "זו", "או", "בית", "בעלה", "של", "זו", "אלא", "לומר", "לך", "כיון", "שיצאה", "שעה", "אחת", "מרשות", "האב", "שוב", "אינו", "יכול", "להפר"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev excluded (fromFather fromHusband : Bool) := fromFather && fromHusband
abbrev vowStands (leftFather husbandAlive : Bool) := leftFather && !husbandAlive

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 4 = ["אמר", "רבא", "ההוא", "כבר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 13).take 4 = ["תנא", "דבי", "רבי", "ישמעאל"]) else
  false

theorem textualCase (f h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 37).take 7 = ["והלא", "מוצאת", "מכלל", "אב", "ומוצאת", "מכלל", "בעל"]) ∧
    (excluded f h = true ↔ f = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 76).take 10 = ["כיון", "שיצאה", "שעה", "אחת", "מרשות", "האב", "שוב", "אינו", "יכול", "להפר"]) ∧
    (vowStands true h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.OnceOutOfTheFathersAuthority
