import VerifiedTalmud.Catalog
/-! 7b:2–3. Count the citation in the introduction and the two sides of the comparison in the response to Rabbi Akiva. The boundary is the opening of the reply, not the first occurrence of the penalty. -/
namespace Talmud.AkivaSharedPhrase
open Catalog

def paragraph2 : List String := ["ואומר", "(במדבר", "ט,", "יג)", "חטאו", "ישא", "אתא", "לרבנן", "והכי", "קאמר", "ר\"ע", "לרבנן", "אמריתו", "מגדף", "לית", "ביה", "מעשה", "מהו", "מגדף", "מברך", "את", "השם", "אלא", "כרת", "דכתיב", "למאי", "אתא"]
def paragraph3 : List String := ["אמרי", "ליה", "ליתן", "כרת", "למקלל", "דכתיב", "במקלל", "((במדבר", "ט,", "יג)", "חטאו", "ישא", "האיש", "ההוא)", "וכתיב", "בפסח", "שני", "(במדבר", "ט,", "יג)", "חטאו", "ישא", "מה", "להלן", "כרת", "אף", "כאן", "כרת"]

def words : List String := paragraph2 ++ paragraph3
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 4).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 10).take 1 = ["ר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 4 = ["חטאו", "ישא", "אתא", "לרבנן"] ∧
     (words.drop 47).take 8 = ["חטאו", "ישא", "מה", "להלן", "כרת", "אף", "כאן", "כרת"]) ∧
    (hits.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 10).take 2 = ["ר\"ע", "לרבנן"] ∧
     (words.drop 27).take 5 = ["אמרי", "ליה", "ליתן", "כרת", "למקלל"]) ∧
    ((hits.filter (· < 27)).length = 1 ∧ (hits.filter (· ≥ 27)).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaSharedPhrase
