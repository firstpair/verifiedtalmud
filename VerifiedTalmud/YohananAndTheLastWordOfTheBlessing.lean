import VerifiedTalmud.Catalog
/-! 22b:15. Both the question and the interpretation end with the same word. It occurs exactly twice, the second time at the very end. The two phrases agree at the beginning and end, with two more words between those endpoints in the interpretation. -/
namespace Talmud.YohananAndTheLastWordOfTheBlessing
open Catalog

def words : List String := ["ואמר", "רבי", "יוחנן", "מניין", "שאין", "מתפללין", "על", "רוב", "הטובה", "שנאמר", "(מלאכי", "ג,", "י)", "הביאו", "את", "כל", "המעשר", "אל", "בית", "האוצר", "וגו'", "מאי", "עד", "בלי", "די", "אמר", "רמי", "בר", "רב", "(יוד)", "עד", "שיבלו", "שפתותיכם", "מלומר", "די"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 24).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «malachi» then decide ((words.drop 10).take 1 = ["(מלאכי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «malachi» = true ∧
     (words.drop 3).take 6 = ["מניין", "שאין", "מתפללין", "על", "רוב", "הטובה"] ∧
     (words.drop 21).take 4 = ["מאי", "עד", "בלי", "די"] ∧
     (words.drop 33).take 2 = ["מלומר", "די"]) ∧
    (hits = [22 + 2, words.length - 1]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «malachi» = true ∧
     (words.drop 22).take 3 = ["עד", "בלי", "די"] ∧
     (words.drop 30).take 5 = ["עד", "שיבלו", "שפתותיכם", "מלומר", "די"]) ∧
    (let a := (words.drop 22).take 3; let b := (words.drop 30).take 5; a.head? = b.head? ∧ a.getLast? = b.getLast? ∧ a.length + 2 = b.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananAndTheLastWordOfTheBlessing
