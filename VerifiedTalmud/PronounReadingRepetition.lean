import VerifiedTalmud.Catalog
/-! 45a:2–3. Count normalized sequences in the question and the discussion including Rabbi Yehuda’s reply. Check that the second instance begins strictly after the first ends, leaving intervening text. -/
namespace Talmud.PronounReadingRepetition
open Catalog

def paragraph2 : List String := ["מאי", "טעמייהו", "דרבנן", "אמר", "קרא", "(ויקרא", "כד,", "יד)", "ורגמו", "אותו", "מאי", "אותו"]
def paragraph3 : List String := ["אילימא", "אותו", "ולא", "אותה", "והכתיב", "(דברים", "יז,", "ה)", "והוצאת", "את", "האיש", "ההוא", "או", "את", "האשה", "ההיא", "אלא", "מאי", "אותו", "אותו", "בלא", "כסותו", "הא", "אותה", "בכסותה", "רבי", "יהודה", "אומר", "אותו", "בלא", "כסותו", "לא", "שנא", "איש", "ולא", "שנא", "אשה"]

def words : List String := paragraph2 ++ paragraph3
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 31).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 38).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 3 = ["אותו", "בלא", "כסותו"]) ∧
    (formula.length = 3 ∧ hits.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 37).take 3 = ["רבי", "יהודה", "אומר"]) ∧
    ((hits[0]?.getD 0) + formula.length < (hits[1]?.getD 0)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PronounReadingRepetition
