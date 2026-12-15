import VerifiedTalmud.Catalog
/-! 89a:7–8. Consider someone claiming a divine message and distinguish hearing from personal commission. Fix receipt and commission. Compare suppression and personal breach without a separate hearer’s violation. -/
namespace Talmud.ProphecyAndTheForumOfAccountability
open Catalog

def paragraph7 : List String := ["מתני׳", "נביא", "השקר", "המתנבא", "מה", "שלא", "שמע", "ומה", "שלא", "נאמר", "לו", "מיתתו", "בידי", "אדם"]
def paragraph8 : List String := ["אבל", "הכובש", "את", "נבואתו", "והמוותר", "על", "דברי", "נביא", "ונביא", "שעבר", "על", "דברי", "עצמו", "מיתתו", "בידי", "שמים", "שנאמר", "(דברים", "יח,", "יט)", "אנכי", "אדרש", "מעמו"]

def words : List String := paragraph7 ++ paragraph8
abbrev human (heard addressed : Bool) := !heard || !addressed
abbrev heavenly (suppressed ignored selfBreach : Bool) := suppressed || ignored || selfBreach

theorem textualCase (h a : Bool) :
    ((words.drop 3).take 11 = ["המתנבא", "מה", "שלא", "שמע", "ומה", "שלא", "נאמר", "לו", "מיתתו", "בידי", "אדם"]) ∧
    (human h a = false ↔ h = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

theorem consequence (s b : Bool) :
    ((words.drop 15).take 15 = ["הכובש", "את", "נבואתו", "והמוותר", "על", "דברי", "נביא", "ונביא", "שעבר", "על", "דברי", "עצמו", "מיתתו", "בידי", "שמים"]) ∧
    (human true true = false ∧ (heavenly s false b = true ↔ s = true ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.ProphecyAndTheForumOfAccountability
