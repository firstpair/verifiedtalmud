import VerifiedTalmud.Catalog
/-! 10a:1–4. At 9b:12–14 Nahman challenges Ulla’s account of Eliezer and the sages. Hold the finding fixed. Both readings reject a claim first made after handing the item over. Following the aligned explanation, Ulla requires an express claim of initial acquisition. Nahman contrasts the wording of the clauses. -/
namespace Talmud.TheFinderAndTheWordInitially
open Catalog

def paragraph1 : List String := ["מתניתין", "מני", "רבנן", "היא", "אלא", "אי", "אמרת", "בעשיר", "ועני", "מחלוקת", "אבל", "מעני", "לעני", "דברי", "הכל", "זכה", "לו", "הא", "מני", "לא", "רבנן", "ולא", "ר'", "אליעזר"]
def paragraph2 : List String := ["אמר", "ליה", "מתני'", "דאמר", "תחילה"]
def paragraph3 : List String := ["הכי", "נמי", "מסתברא", "דקתני", "סיפא", "אם", "משנתנה", "לו", "אמר", "אני", "זכיתי", "בה", "תחילה", "לא", "אמר", "כלום", "תחילה", "בסיפא", "למה", "לי", "פשיטא", "אע\"ג", "דלא", "אמר", "תחילה", "תחילה", "קאמר", "אלא", "לאו", "הא", "קמ\"ל", "רישא", "דאמר", "תחילה"]
def paragraph4 : List String := ["ואידך", "תנא", "סיפא", "לגלויי", "רישא", "סיפא", "דאמר", "תחילה", "רישא", "דלא", "אמר", "תחילה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
def context9bp14 : List String := ["אמר", "ליה", "רב", "נחמן", "לעולא", "ולימא", "מר", "מעני", "לעני", "מחלוקת", "דהא", "מציאה", "הכל", "עניים", "אצלה", "ותנן", "היה", "רוכב", "על", "גבי", "בהמה", "וראה", "את", "המציאה", "ואמר", "לחבירו", "תנה", "לי", "נטלה", "ואמר", "אני", "זכיתי", "בה", "זכה", "בה"]
def context9bp12 : List String := ["דר'", "אליעזר", "סבר", "מגו", "דאי", "בעי", "מפקר", "נכסיה", "והוי", "עני", "וחזי", "ליה", "השתא", "נמי", "חזי", "ליה", "ומגו", "דזכי", "לנפשיה", "זכי", "נמי", "לחבריה", "ורבנן", "סברי", "חד", "מגו", "אמרינן", "תרי", "מגו", "לא", "אמרינן"]
abbrev succeeds1949 (requireInitial explicitClaim delivered : Bool) := !delivered && (!requireInitial || explicitClaim)
def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context9bp14.drop 2).take 2 = ["רב", "נחמן"]) else
  if p = «ulla» then decide ((context9bp14.drop 4).take 1 = ["לעולא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context9bp12.drop 0).take 2 = ["דר'", "אליעזר"]) else
  false

theorem textualCase (r d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 19).take 5 = ["לא", "רבנן", "ולא", "ר'", "אליעזר"] ∧
     (words.drop 26).take 3 = ["מתני'", "דאמר", "תחילה"] ∧
     (words.drop 34).take 11 = ["אם", "משנתנה", "לו", "אמר", "אני", "זכיתי", "בה", "תחילה", "לא", "אמר", "כלום"]) ∧
    (succeeds1949 r true d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

theorem consequence (e d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 60).take 3 = ["רישא", "דאמר", "תחילה"] ∧
     (words.drop 68).take 7 = ["סיפא", "דאמר", "תחילה", "רישא", "דלא", "אמר", "תחילה"]) ∧
    (succeeds1949 true e d ≠ succeeds1949 false e d ↔ e = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases d <;> decide

end Talmud.TheFinderAndTheWordInitially
