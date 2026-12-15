import VerifiedTalmud.Catalog
/-! 71a:16. Meat sacrificed on the evening of the first day may not remain until the first morning; the number counts mornings after the offering. A baraita on Deuteronomy 16:4; the model holds the prohibition to the first morning, not the second. -/
namespace Talmud.MeatLeftOverToTheMorning
open Catalog

def words : List String := ["מאי", "היא", "דתניא", "(דברים", "טז,", "ד)", "לא", "ילין", "מן", "הבשר", "אשר", "תזבח", "בערב", "ביום", "הראשון", "לבקר"]

abbrev forbiddenUntil (firstDay : Bool) (morningOf : Nat) : Bool := firstDay && decide (morningOf = 1)

theorem textualCase  :
    ((words.drop 10).take 6 = ["אשר", "תזבח", "בערב", "ביום", "הראשון", "לבקר"]) ∧
    (forbiddenUntil true 1 = true ∧ forbiddenUntil false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 3 = ["מאי", "היא", "דתניא"]) ∧
    (forbiddenUntil true 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeatLeftOverToTheMorning
