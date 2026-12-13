import VerifiedTalmud.Catalog
/-! 17a:6. The same four words recur on either side of the transition to Akiva’s reading. The objection concerns their interpretation. The suggested two-word replacement keeps the pronoun and changes the preceding verb. -/
namespace Talmud.YishmaelAndAkivaOnTheRepeatedQuestion
open Catalog

def words : List String := ["בשלמא", "לרבי", "ישמעאל", "היינו", "דכתיב", "(במדבר", "יא,", "כב)", "הצאן", "ובקר", "ישחט", "להם", "אלא", "לר'", "עקיבא", "מאי", "הצאן", "ובקר", "ישחט", "להם", "ינחר", "להם", "מיבעי", "ליה", "נחירה", "שלהן", "זו", "היא", "שחיטתן"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 8).take 4).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 2 = ["לרבי", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 14).take 1 = ["עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 3 = ["בשלמא", "לרבי", "ישמעאל"] ∧
     (words.drop 12).take 3 = ["אלא", "לר'", "עקיבא"] ∧
     (words.drop 15).take 5 = ["מאי", "הצאן", "ובקר", "ישחט", "להם"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 4 ≤ 14 ∧ 14 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 10).take 2 = ["ישחט", "להם"] ∧
     (words.drop 20).take 4 = ["ינחר", "להם", "מיבעי", "ליה"] ∧
     (words.drop 26).take 3 = ["זו", "היא", "שחיטתן"]) ∧
    (let a := (words.drop 10).take 2; let b := (words.drop 20).take 2; a.head? ≠ b.head? ∧ a.tail = b.tail) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YishmaelAndAkivaOnTheRepeatedQuestion
