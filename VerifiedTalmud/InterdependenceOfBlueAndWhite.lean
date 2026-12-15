import VerifiedTalmud.Catalog
/-! 38b:1. Model the mutual dependence attributed to Rabbi Yehuda HaNasi. The first result is white and the second blue. Hold all other conditions fixed. Fulfillment of either component requires both to be present. -/
namespace Talmud.InterdependenceOfBlueAndWhite
open Catalog

def words : List String := ["אילימא", "חיסר", "מצוה", "דלבן", "וקיים", "מצוה", "דתכלת", "לרבי", "עכובי", "מעכב", "אהדדי"]

abbrev fulfilled (white blue : Bool) := (white && blue, blue && white)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 7).take 1 = ["לרבי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 1).take 6 = ["חיסר", "מצוה", "דלבן", "וקיים", "מצוה", "דתכלת"] ∧
     (words.drop 7).take 4 = ["לרבי", "עכובי", "מעכב", "אהדדי"]) ∧
    (fulfilled false b = (false,false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (w b : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 8).take 3 = ["עכובי", "מעכב", "אהדדי"]) ∧
    ((fulfilled w b).1 = (fulfilled w b).2 ∧ ((fulfilled w b).1 = true ↔ w = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases b <;> decide

end Talmud.InterdependenceOfBlueAndWhite
