import VerifiedTalmud.Catalog
/-! 75a:2–3. The first flag says he puts it out of his mind, the second that he tells it to others; one Sage reads the verse one way and one the other, so either relieves it. Rabbi Ammi and Rabbi Assi dispute it; the text does not say which holds which view. Bavli רבי אסי is entered as rabbi-assi. -/
namespace Talmud.WorryInAMansHeart
open Catalog

def paragraph2 : List String := ["(משלי", "יב,", "כה)", "דאגה", "בלב", "איש", "ישחנה", "רבי", "אמי", "ורבי", "אסי", "חד", "אמר", "ישחנה", "מדעתו", "וחד", "אמר", "ישיחנה", "לאחרים"]
def paragraph3 : List String := ["(ישעיהו", "סה,", "כה)", "ונחש", "עפר", "לחמו", "ר'", "אמי", "ורבי", "אסי", "חד", "אמר", "אפילו", "אוכל", "כל", "מעדני", "עולם", "טועם", "בהם", "טעם", "עפר", "וחד", "אמר", "אפילו", "אוכל", "כל", "מעדני", "עולם", "אין", "דעתו", "מיושבת", "עליו", "עד", "שיאכל", "עפר"]

def words : List String := paragraph2 ++ paragraph3
abbrev relieved (putsAside tellsOthers : Bool) : Bool := putsAside || tellsOthers
abbrev disputant (p : Person) : Bool := decide (p = «rabbi-ammi») || decide (p = «rabbi-assi»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 7).take 2 = ["רבי", "אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 9).take 2 = ["ורבי", "אסי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 11).take 8 = ["חד", "אמר", "ישחנה", "מדעתו", "וחד", "אמר", "ישיחנה", "לאחרים"]) ∧
    (relieved a b = true ↔ (a = true ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 36).take 4 = ["טועם", "בהם", "טעם", "עפר"]) ∧
    (disputant «rabbi-ammi» = true ∧ disputant «rabbi-assi» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WorryInAMansHeart
