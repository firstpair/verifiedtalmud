import VerifiedTalmud.Catalog
/-! 10b:5. Rabbi Elazar specifies two distinct necessary thresholds for liability. Reaching a threshold alone does not establish liability. -/
namespace Talmud.TwoSacredThresholds
open Catalog

def words : List String := ["אמר", "רבי", "אלעזר", "וכי", "יש", "נוגע", "שהוא", "חייב", "הא", "כיצד", "כל", "דבר", "שיש", "לו", "מתירין", "אינו", "חייב", "עד", "שיקרבו", "מתירין", "וכל", "דבר", "שאין", "לו", "מתירין", "אינו", "חייב", "עד", "שיקדש", "בכלי"]

def reached (p : Person) (permits offered vessel : Bool) :=
  p = «rabbi-elazar-b-pedat» && (if permits then offered else vessel)
theorem classify (a b : Bool) :
    reached «rabbi-elazar-b-pedat» true a b ≠ reached «rabbi-elazar-b-pedat» false a b ↔ a ≠ b := by
  cases a <;> cases b <;> decide
theorem shared (a b : Bool) :
    (∀ kind, reached «rabbi-elazar-b-pedat» kind a b = true) ↔ a = true ∧ b = true := by
  simp [Bool.forall_bool, reached, and_comm]
theorem wording :
    (words.drop 15).take 3 = (words.drop 25).take 3 ∧
    (words.drop 17).take 3 = ["עד","שיקרבו","מתירין"] ∧
    words.drop 27 = ["עד","שיקדש","בכלי"] := by decide

end Talmud.TwoSacredThresholds
