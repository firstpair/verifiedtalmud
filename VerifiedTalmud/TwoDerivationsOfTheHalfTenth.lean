import VerifiedTalmud.Catalog
/-! 87b:2–3. The pair records use of the repetition and of the prefixed conjunction to establish the half measure. The Sages assign the repetition to the half measure. Meir uses the conjunction while the Sages decline that inference. Each reading provides one of the two grounds for the half measure. -/
namespace Talmud.TwoDerivationsOfTheHalfTenth
open Catalog

def paragraph2 : List String := ["וחכמים", "אומרים", "לא", "היה", "שם", "אלא", "עשרון", "אחד", "שנאמר", "(במדבר", "כט,", "ד)", "ועשרון", "אחד", "לכבש", "האחד", "אם", "כן", "מה", "תלמוד", "לאמר", "עשרון", "עשרון", "לרבות", "חצי", "עשרון"]
def paragraph3 : List String := ["ור'", "מאיר", "חצי", "עשרון", "מנא", "ליה", "נפקא", "ליה", "מועשרון", "ורבנן", "וי\"ו", "לא", "דרשי"]

def words : List String := paragraph2 ++ paragraph3
abbrev half120 (meir : Bool) := if meir then (false,true) else (true,false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 26).take 2 = ["ור'", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 6 = ["לא", "היה", "שם", "אלא", "עשרון", "אחד"] ∧
     (words.drop 21).take 5 = ["עשרון", "עשרון", "לרבות", "חצי", "עשרון"]) ∧
    (half120 false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 26).take 9 = ["ור'", "מאיר", "חצי", "עשרון", "מנא", "ליה", "נפקא", "ליה", "מועשרון"] ∧
     (words.drop 35).take 4 = ["ורבנן", "וי\"ו", "לא", "דרשי"]) ∧
    ((half120 m).1 ≠ (half120 m).2 ∧ (half120 m).2 = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoDerivationsOfTheHalfTenth
