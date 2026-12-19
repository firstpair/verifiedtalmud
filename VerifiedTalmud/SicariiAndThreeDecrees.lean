import VerifiedTalmud.Catalog
/-! 55b:13. The issue is whether courts applied the procedure, not whether coercive seizure occurred. In Rabbi Asi’s first two periods the threat rules out the expectation of later recovery in this explanation. The former owner can contemplate a later claim. The model locates the procedural change at that decree without treating coercion as ordinary consent. -/
namespace Talmud.SicariiAndThreeDecrees
open Catalog

def words : List String := ["גמ׳", "השתא", "בהרוגי", "המלחמה", "לא", "היה", "בה", "סיקריקון", "מהרוגי", "מלחמה", "ואילך", "יש", "בה", "סיקריקון"]

def context55bp14 : List String := ["אמר", "רב", "יהודה", "לא", "דנו", "בה", "דין", "סיקריקון", "קאמר", "דאמר", "רבי", "אסי", "ג'", "גזירות", "גזרו", "גזרתא", "קמייתא", "כל", "דלא", "קטיל", "ליקטלוהו", "מציעתא", "כל", "דקטיל", "לייתי", "ארבע", "זוזי", "בתרייתא", "כל", "דקטיל", "ליקטלוהו", "הלכך", "קמייתא", "ומציעתא", "כיון", "דקטלי", "אגב", "אונסיה", "גמר", "ומקני"]
def context55bp15 : List String := ["בתרייתא", "אמרי", "האידנא", "לישקול", "למחר", "תבענא", "ליה", "בדינא:"]
inductive Decree where
  | first | middle | last
  deriving DecidableEq
def expectsRecourse (d : Decree) := decide (d = .last)
def applyProcedure (d : Decree) := expectsRecourse d
def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context55bp14.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rabbi-assi» then decide ((context55bp14.drop 9).take 3 = ["דאמר", "רבי", "אסי"]) else
  false

theorem textualCase (d : Decree) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 2).take 6 = ["בהרוגי", "המלחמה", "לא", "היה", "בה", "סיקריקון"]) ∧
    (((context55bp14.drop 3).take 5 = ["לא", "דנו", "בה", "דין", "סיקריקון"] ∧ (context55bp15.drop 4).take 4 = ["למחר", "תבענא", "ליה", "בדינא:"]) ∧ (applyProcedure d = false ↔ d = .first ∨ d = .middle)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 8).take 6 = ["מהרוגי", "מלחמה", "ואילך", "יש", "בה", "סיקריקון"]) ∧
    (((context55bp14.drop 3).take 5 = ["לא", "דנו", "בה", "דין", "סיקריקון"] ∧ (context55bp15.drop 4).take 4 = ["למחר", "תבענא", "ליה", "בדינא:"]) ∧ (expectsRecourse .last = true ∧ applyProcedure .last ≠ applyProcedure .middle)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SicariiAndThreeDecrees
