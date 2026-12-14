import VerifiedTalmud.Catalog
/-! 15b:3–6. The first flag marks a loss that would otherwise occur, the second a large one. Where no loss is at stake Rabbi Yehoshua gives no license. The Sages took account of a great loss and not of a small one. The objector, Rav Yirmeya, is left unnamed. -/
namespace Talmud.LargeLossAndSmallLoss
open Catalog

def paragraph3 : List String := ["וא\"ל", "ואפילו", "לרבי", "יהושע", "נמי", "אינה", "היא", "המדה", "דהא", "מודה", "ר\"א", "ורבי", "יהושע", "ששורף", "זו", "בפני", "עצמה", "וזו", "בפני", "עצמה"]
def paragraph4 : List String := ["ואמאי", "אינה", "היא", "המדה", "מדה", "ומדה", "היא"]
def paragraph5 : List String := ["שאני", "התם", "דאיכא", "הפסד", "חולין"]
def paragraph6 : List String := ["מתקיף", "לה", "רב", "ירמיה", "מתניתין", "נמי", "איכא", "הפסד", "דעצים", "א\"ל", "ההוא", "סבא", "להפסד", "מרובה", "חששו", "להפסד", "מועט", "לא", "חששו"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev mayDefile (loss large : Bool) := loss && large

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 2).take 3 = ["לרבי", "יהושע", "נמי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 27).take 5 = ["שאני", "התם", "דאיכא", "הפסד", "חולין"]) ∧
    (mayDefile false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 44).take 7 = ["להפסד", "מרובה", "חששו", "להפסד", "מועט", "לא", "חששו"]) ∧
    (mayDefile true true = true ∧ mayDefile true false = false ∧ mayDefile b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.LargeLossAndSmallLoss
