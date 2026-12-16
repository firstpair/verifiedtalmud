import VerifiedTalmud.Catalog
/-! 39b:3. For the Festival case posed here, Beit Shammai require suitability for drinking. Beit Hillel permit heating even without it. The challenge would exclude Beit Hillel only if the prohibited washing includes feet. The next answer discusses rinsing the whole body, removing that premise. -/
namespace Talmud.FeetOrTheWholeBody
open Catalog

def words : List String := ["אימא", "סיפא", "בי\"ט", "כחמין", "שהוחמו", "בי\"ט", "ואסורין", "ברחיצה", "ומותרין", "בשתיה", "לימא", "תנן", "סתמא", "כבית", "שמאי", "דתנן", "בית", "שמאי", "אומרים", "לא", "יחם", "אדם", "חמין", "לרגליו", "אא\"כ", "ראויין", "לשתיה", "וב\"ה", "מתירין"]

abbrev feet841 (hillel drinkable : Bool) := hillel || drinkable

theorem textualCase (drinkable : Bool) :
    ((words.drop 16).take 13 = ["בית", "שמאי", "אומרים", "לא", "יחם", "אדם", "חמין", "לרגליו", "אא\"כ", "ראויין", "לשתיה", "וב\"ה", "מתירין"]) ∧
    (feet841 true drinkable ≠ feet841 false drinkable ↔ drinkable = false) := by
  refine ⟨by decide, ?_⟩
  cases drinkable <;> decide

theorem consequence (includesFeet drinkable : Bool) :
    ((words.drop 6).take 4 = ["ואסורין", "ברחיצה", "ומותרין", "בשתיה"] ∧
     (words.drop 10).take 5 = ["לימא", "תנן", "סתמא", "כבית", "שמאי"]) ∧
    ((includesFeet && feet841 true drinkable) = true ↔ includesFeet = true) := by
  refine ⟨by decide, ?_⟩
  cases includesFeet <;> cases drinkable <;> decide

end Talmud.FeetOrTheWholeBody
