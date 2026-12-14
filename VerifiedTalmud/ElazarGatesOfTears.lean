import VerifiedTalmud.Catalog
/-! 32b:5. In Rabbi Elazar’s statement count occurrences of the verb and identify the one immediately preceded by the negative particle. The mention of the gates of tears falls between the second and third occurrences of the verb. The appeal about tears follows the last. -/
namespace Talmud.ElazarGatesOfTears
open Catalog

def words : List String := ["וא\"ר", "אלעזר", "מיום", "שחרב", "בית", "המקדש", "ננעלו", "שערי", "תפלה", "שנאמר", "(איכה", "ג,", "ח)", "גם", "כי", "אזעק", "ואשוע", "שתם", "תפלתי", "ואע\"פ", "ששערי", "תפלה", "ננעלו", "שערי", "דמעה", "לא", "ננעלו", "שנאמר", "(תהלים", "לט,", "יג)", "שמעה", "תפלתי", "ה'", "ושועתי", "האזינה", "אל", "דמעתי", "אל", "תחרש"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 6).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 6).take 3 = ["ננעלו", "שערי", "תפלה"] ∧
     (words.drop 20).take 3 = ["ששערי", "תפלה", "ננעלו"] ∧
     (words.drop 23).take 4 = ["שערי", "דמעה", "לא", "ננעלו"]) ∧
    (hits.length = 3 ∧ hits.filter (fun i => letters (words.getD (i-1) "") == letters "לא") = [26]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 23).take 4 = ["שערי", "דמעה", "לא", "ננעלו"] ∧
     (words.drop 36).take 4 = ["אל", "דמעתי", "אל", "תחרש"]) ∧
    ((hits.filter (· < 24)).length = 2 ∧ hits.reverse.headD 0 < 37) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElazarGatesOfTears
