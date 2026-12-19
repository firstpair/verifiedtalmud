import VerifiedTalmud.Catalog
/-! 84b:1–2. Has benefit. Not tevel. -/
namespace Talmud.DoubtfulProduceBenefit
open Catalog

def paragraph1 : List String := ["וחכ\"א", "קורא", "שם", "ואין", "צריך", "להפריש", "מאי", "לאו", "למ\"ד", "ספקו", "טובל", "קסבר", "אית", "ליה", "טובת", "הנאה", "וכיון", "דאית", "ליה", "טובת", "הנאה", "לא", "מהניא"]
def paragraph2 : List String := ["ולמאן", "דאמר", "[אינו]", "קורא", "שם", "קסבר", "ספקו", "אינו", "טובל", "וכל", "שספקו", "אינו", "טובל", "לית", "ליה", "טובת", "הנאה", "ושרי", "ליה", "לאיתהנויי"]

def words : List String := paragraph1 ++ paragraph2
abbrev views5627 : Nat := 2

theorem textualCase  :
    ((words.drop 11).take 5 = ["קסבר", "אית", "ליה", "טובת", "הנאה"]) ∧
    (views5627 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 4 = ["קסבר", "ספקו", "אינו", "טובל"]) ∧
    (views5627 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoubtfulProduceBenefit
