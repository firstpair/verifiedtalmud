import VerifiedTalmud.Catalog
/-! 18a:11–12. Model being subject to judgment as necessary for judging others. Use the king and High Priest as characterized in this comparison. Neither office is a counterexample. -/
namespace Talmud.JudgingAndBeingSubjectToJudgment
open Catalog

def paragraph11 : List String := ["גמ׳", "כהן", "גדול", "דן", "פשיטא", "דנין", "אותו", "איצטריכא", "ליה", "הא", "נמי", "פשיטא", "אי", "לא", "דיינינן", "ליה", "איהו", "היכי", "דיין", "והכתיב", "(צפניה", "ב,", "א)", "התקוששו", "וקושו", "ואמר", "ר\"ל", "קשט", "עצמך", "ואחר", "כך", "קשט", "אחרים"]
def paragraph12 : List String := ["אלא", "איידי", "דקא", "בעי", "למיתני", "מלך", "לא", "דן", "ולא", "דנין", "אותו", "תנא", "נמי", "כה\"ג", "דן", "ודנין", "ואי", "בעית", "אימא", "הא", "קמ\"ל", "כדתניא", "כהן", "גדול", "שהרג", "את", "הנפש", "במזיד", "נהרג", "בשוגג", "גולה", "ועובר", "על", "עשה", "ועל", "לא", "תעשה", "והרי", "הוא", "כהדיוט", "לכל", "דבריו"]

def words : List String := paragraph11 ++ paragraph12
abbrev consistent (judges judged : Bool) := !judges || judged

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 26).take 1 = ["ר\"ל"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 12).take 7 = ["אי", "לא", "דיינינן", "ליה", "איהו", "היכי", "דיין"] ∧
     (words.drop 25).take 8 = ["ואמר", "ר\"ל", "קשט", "עצמך", "ואחר", "כך", "קשט", "אחרים"]) ∧
    (consistent true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 38).take 11 = ["מלך", "לא", "דן", "ולא", "דנין", "אותו", "תנא", "נמי", "כה\"ג", "דן", "ודנין"]) ∧
    (consistent false false = true ∧ consistent true true = true ∧ consistent true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudgingAndBeingSubjectToJudgment
