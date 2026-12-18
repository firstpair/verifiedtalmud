import VerifiedTalmud.Catalog
/-! 7a:7. Rav Yosef’s alternative answer to Rav Huna at 7a:6 concerns Rabbi Yehuda’s ruling at 7a:3. Test when placement changes what chronology alone establishes. Hold placement among settled rulings fixed. Treat deviation and withdrawal as separate sufficient grounds for disadvantage. -/
namespace Talmud.ASettledRuleWithoutChronology
open Catalog

def words : List String := ["ואי", "בעית", "אימא", "משום", "דקתני", "לה", "גבי", "הלכתא", "פסיקתא", "כל", "המשנה", "ידו", "על", "התחתונה", "וכל", "החוזר", "בו", "ידו", "על", "התחתונה"]

def context7ap6 : List String := ["ורב", "הונא", "כי", "לא", "אמרינן", "אין", "סדר", "בחדא", "מסכת'", "בתרי", "מסכתי", "אמרינן", "ורב", "יוסף", "כולה", "נזיקין", "חדא", "מסכת'", "היא"]
def context7ap3 : List String := ["אלא", "הלכה", "כרבי", "יהודה", "למה", "לי", "פשיטא", "דמחלוקת", "ואחר", "כך", "סתם", "הלכתא", "כסתם"]
abbrev settled2113 (ordered decisive : Bool) := ordered || decisive
def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context7ap6.drop 0).take 2 = ["ורב", "הונא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context7ap6.drop 12).take 2 = ["ורב", "יוסף"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context7ap3.drop 2).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase (o d : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 6 = ["משום", "דקתני", "לה", "גבי", "הלכתא", "פסיקתא"]) ∧
    (settled2113 o d ≠ o ↔ o = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> decide

theorem consequence (c w : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 11 = ["כל", "המשנה", "ידו", "על", "התחתונה", "וכל", "החוזר", "בו", "ידו", "על", "התחתונה"]) ∧
    ((c || w) ≠ c ↔ c = false ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> decide

end Talmud.ASettledRuleWithoutChronology
