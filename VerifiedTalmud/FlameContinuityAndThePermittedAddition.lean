import VerifiedTalmud.Catalog
/-! 53a:5–7. Fix continuity and consider only the permitted increment in the absence of the decree. Compare the underlying reasoning with the restriction due to confusion with the initial flame. -/
namespace Talmud.FlameContinuityAndThePermittedAddition
open Catalog

def paragraph5 : List String := ["וכי", "תימא", "הך", "איסורא", "אזל", "ליה", "והא", "אחרינא", "הוא", "ובידא", "דישראל", "קא", "מתילדא", "אלא", "הא", "דתניא", "המוציא", "שלהבת", "לר\"ה", "חייב", "אמאי", "חייב", "מה", "שעקר", "לא", "הניח", "ומה", "שהניח", "לא", "עקר"]
def paragraph6 : List String := ["אלא", "לעולם", "דאיסורא", "נמי", "איתיה", "וכי", "קא", "מברך", "אתוספתא", "דהתירא", "קא", "מברך", "אי", "הכי", "נכרי", "מנכרי", "נמי"]
def paragraph7 : List String := ["אין", "ה\"נ", "גזרה", "משום", "נכרי", "ראשון", "ועמוד", "ראשון:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev blessing (addition decree : Bool) := addition && !decree

theorem textualCase (a : Bool) :
    ((words.drop 31).take 4 = ["לעולם", "דאיסורא", "נמי", "איתיה"] ∧
     (words.drop 38).take 4 = ["אתוספתא", "דהתירא", "קא", "מברך"]) ∧
    (blessing a false = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 42).take 5 = ["אי", "הכי", "נכרי", "מנכרי", "נמי"] ∧
     (words.drop 49).take 6 = ["גזרה", "משום", "נכרי", "ראשון", "ועמוד", "ראשון:"]) ∧
    (blessing a true ≠ blessing a false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FlameContinuityAndThePermittedAddition
