import VerifiedTalmud.Catalog
/-! 89a:14. Classify a single received message by role, failure to voice it, and failure to heed it. This tests logical overlap of descriptions, without asserting a historical instance or multiple penalties. The baraita assigns all three failures to heavenly judgment. Ignoring the message enters under either role, suppression requires being entrusted with it. -/
namespace Talmud.ThreeReadingsOfNotHearing
open Catalog

def words : List String := ["הכובש", "את", "נבואתו", "והמוותר", "על", "דברי", "נביא", "ונביא", "שעבר", "על", "דברי", "עצמו", "מיתתן", "בידי", "שמים", "דכתיב", "(דברים", "יח,", "יט)", "והאיש", "אשר", "לא", "ישמע", "קרי", "ביה", "לא", "ישמיע", "וקרי", "ביה", "לא", "ישמע", "אל", "דברי", "וכתיב", "אנכי", "אדרש", "מעמו", "בידי", "שמים:"]

abbrev cases1472 (prophet silent ignores : Bool) := (prophet && silent, !prophet && ignores, prophet && ignores)

theorem textualCase (p s i : Bool) :
    ((words.drop 0).take 12 = ["הכובש", "את", "נבואתו", "והמוותר", "על", "דברי", "נביא", "ונביא", "שעבר", "על", "דברי", "עצמו"] ∧
     (words.drop 23).take 4 = ["קרי", "ביה", "לא", "ישמיע"]) ∧
    (((cases1472 p s i).1 = true ∧ (cases1472 p s i).2.2 = true) ↔ p = true ∧ s = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> cases i <;> decide

theorem consequence (p s i : Bool) :
    ((words.drop 27).take 12 = ["וקרי", "ביה", "לא", "ישמע", "אל", "דברי", "וכתיב", "אנכי", "אדרש", "מעמו", "בידי", "שמים:"]) ∧
    ((cases1472 p s i ≠ (false,false,false)) ↔ i = true ∨ (p = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> cases i <;> decide

end Talmud.ThreeReadingsOfNotHearing
