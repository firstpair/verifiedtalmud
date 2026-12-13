import VerifiedTalmud.Catalog
/-! 59a:5. Count the three instances of the same verb. The last one immediately follows the negation in the clause about tears. The first citation precedes the second occurrence of the verb. The final appeal follows the negated occurrence. -/
namespace Talmud.EleazarGatesOfTears
open Catalog

def words : List String := ["א\"ר", "אלעזר", "מיום", "שנחרב", "בית", "המקדש", "ננעלו", "שערי", "תפלה", "שנאמר", "(איכה", "ג,", "ח)", "גם", "כי", "אזעק", "ואשוע", "שתם", "תפלתי", "ואע\"פ", "ששערי", "תפלה", "ננעלו", "שערי", "דמעות", "לא", "ננעלו", "שנאמר", "(תהלים", "לט,", "יג)", "שמעה", "תפלתי", "ה'", "ושועתי", "האזינה", "אל", "דמעתי", "אל", "תחרש"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 6).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 6).take 3 = ["ננעלו", "שערי", "תפלה"] ∧
     (words.drop 23).take 4 = ["שערי", "דמעות", "לא", "ננעלו"]) ∧
    (hits.length = 3 ∧ hits.getLast?.getD 0 = 23 + 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 17).take 2 = ["שתם", "תפלתי"] ∧
     (words.drop 20).take 3 = ["ששערי", "תפלה", "ננעלו"] ∧
     (words.drop 36).take 4 = ["אל", "דמעתי", "אל", "תחרש"]) ∧
    (hits.headD 0 < 17 ∧ 17 < hits[1]?.getD 0 ∧ hits.getLast?.getD 0 < 36) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EleazarGatesOfTears
