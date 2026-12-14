import VerifiedTalmud.Catalog
/-! 35b:11. A true flag marks milk of a permitted animal. The passage also separates them by color. Here only curdling is compared. -/
namespace Talmud.MilkThatCurdles
open Catalog

def words : List String := ["גמ׳", "חלב", "למאי", "ניחוש", "לה", "אי", "משום", "איחלופי", "טהור", "חיור", "טמא", "ירוק", "ואי", "משום", "איערובי", "ניקום", "דאמר", "מר", "חלב", "טהור", "עומד", "חלב", "טמא", "אינו", "עומד"]

abbrev curdles (pure : Bool) := pure

theorem textualCase (p : Bool) :
    ((words.drop 18).take 7 = ["חלב", "טהור", "עומד", "חלב", "טמא", "אינו", "עומד"]) ∧
    (curdles p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 8).take 4 = ["טהור", "חיור", "טמא", "ירוק"]) ∧
    (curdles a ≠ curdles b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MilkThatCurdles
