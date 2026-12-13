import VerifiedTalmud.Catalog
/-! 38b:12. Both versions preserve the full eight-word formula invoking Moses at Sinai. The marker of the alternative separates them. The final three words begin immediately after the second copy of the formula. The first copy leads instead to the marker for another report. -/
namespace Talmud.SinaiFormulaAndQuestion
open Catalog

def words : List String := ["כשבאתי", "והרציתי", "דברים", "לפני", "ר'", "אליעזר", "אמר", "לי", "ברית", "הן", "הן", "הדברים", "שנאמרו", "לו", "למשה", "בסיני", "איכא", "דאמרי", "ברית", "הן", "הן", "הדברים", "שנאמרו", "לו", "למשה", "בסיני", "ולא", "טעמא", "בעיא"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 8).take 8).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 5).take 1 = ["אליעזר"]) else
  if p = «moses» then decide ((words.drop 14).take 1 = ["למשה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «moses» = true ∧
     (words.drop 8).take 8 = ["ברית", "הן", "הן", "הדברים", "שנאמרו", "לו", "למשה", "בסיני"] ∧
     (words.drop 16).take 2 = ["איכא", "דאמרי"]) ∧
    (hits.length = 2 ∧ hits.headD 0 < 16 ∧ 16 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «moses» = true ∧
     (words.drop 16).take 2 = ["איכא", "דאמרי"] ∧
     (words.drop 26).take 3 = ["ולא", "טעמא", "בעיא"]) ∧
    (hits.getLast?.getD 0 + formula.length + 3 = words.length ∧ hits.headD 0 + formula.length = 16) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinaiFormulaAndQuestion
