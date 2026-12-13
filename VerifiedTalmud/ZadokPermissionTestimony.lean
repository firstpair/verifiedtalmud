import VerifiedTalmud.Catalog
/-! 78a:12. Test what a single observed request for permission establishes when the speaker was already a senior scholar. -/
namespace Talmud.ZadokPermissionTestimony
open Catalog

def words : List String := ["מאי", "קא", "מיבעי", "להו", "הכי", "קא", "מיבעי", "להו", "כי", "הא", "דאמר", "רב", "אידי", "בר", "אבין", "דבר", "זה", "הניחו", "להם", "לבי", "נשיאה", "כדי", "להתגדר", "בו", "צריך", "ליטול", "רשות", "או", "דילמא", "כיון", "דזקן", "ויושב", "בישיבה", "אין", "צריך", "עמד", "ר'", "צדוק", "בן", "חלוקה", "על", "רגליו", "ואמר", "אני", "ראיתי", "את", "רבי", "יוסי", "בן", "זימרא", "שזקן", "ויושב", "בישיבה", "היה", "ועמד", "במעלה", "מזקנו", "של", "זה", "ונטל", "רשות", "להתיר", "בכורות"]

def consistent (obligatory voluntary asked : Bool) := asked == (obligatory || voluntary)

def inPassage (p : Person) : Bool :=
  if p = «rav-tzadok-b-haluka» then decide ((words.drop 37).take 3 = ["צדוק", "בן", "חלוקה"]) else
  if p = «rabbi-yosei-b-zimra» then decide ((words.drop 46).take 4 = ["רבי", "יוסי", "בן", "זימרא"]) else
  false

theorem ambiguity  :
    (inPassage «rav-tzadok-b-haluka» = true ∧
     inPassage «rabbi-yosei-b-zimra» = true ∧
     (words.drop 50).take 4 = ["שזקן", "ויושב", "בישיבה", "היה"] ∧
     (words.drop 59).take 4 = ["ונטל", "רשות", "להתיר", "בכורות"]) ∧
    (consistent true false true = true ∧ consistent false true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem assumption (r : Bool) :
    (inPassage «rav-tzadok-b-haluka» = true ∧
     inPassage «rabbi-yosei-b-zimra» = true ∧
     (words.drop 24).take 11 = ["צריך", "ליטול", "רשות", "או", "דילמא", "כיון", "דזקן", "ויושב", "בישיבה", "אין", "צריך"]) ∧
    (consistent r false true = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ZadokPermissionTestimony
