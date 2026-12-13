import VerifiedTalmud.Catalog
/-! 24b:6. The whole paragraph contains four instances, including two in the questions about the verse. Bound the biblical quotation by the introductory formula and the first redundancy question. The comment repeats the expression twice more. -/
namespace Talmud.HizkiyahSecondMorning
open Catalog

def words : List String := ["גמ׳", "מ\"ט", "לפי", "שאין", "שורפין", "קדשים", "ביו\"ט", "מנהני", "מילי", "אמר", "חזקיה", "וכן", "תנא", "דבי", "חזקיה", "אמר", "קרא", "(שמות", "יב,", "י)", "ולא", "תותירו", "ממנו", "עד", "בקר", "והנותר", "ממנו", "עד", "בקר", "שאין", "ת\"ל", "עד", "בקר", "מה", "ת\"ל", "עד", "בקר", "בא", "הכתוב", "ליתן", "לו", "בקר", "שני", "לשריפתו"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 23).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 10).take 1 = ["חזקיה"]) else
  false

theorem textualCase  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 20).take 5 = ["ולא", "תותירו", "ממנו", "עד", "בקר"] ∧
     (words.drop 25).take 4 = ["והנותר", "ממנו", "עד", "בקר"] ∧
     (words.drop 29).take 4 = ["שאין", "ת\"ל", "עד", "בקר"] ∧
     (words.drop 33).take 4 = ["מה", "ת\"ל", "עד", "בקר"]) ∧
    (hits.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 15).take 2 = ["אמר", "קרא"] ∧
     (words.drop 29).take 2 = ["שאין", "ת\"ל"] ∧
     (words.drop 37).take 7 = ["בא", "הכתוב", "ליתן", "לו", "בקר", "שני", "לשריפתו"]) ∧
    ((hits.filter (fun i => 15 < i && i < 29)).length = 2 ∧ hits.getLast?.getD 0 < 37) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HizkiyahSecondMorning
