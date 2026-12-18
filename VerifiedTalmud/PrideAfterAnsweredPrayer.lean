import VerifiedTalmud.Catalog
/-! 8a:9. His prayer must have succeeded and he must have become proud of it. Anger requires a prayer that succeeded. -/
namespace Talmud.PrideAfterAnsweredPrayer
open Catalog

def words : List String := ["ואם", "לחש", "ועלתה", "בידו", "ומגיס", "דעתו", "עליו", "מביא", "אף", "לעולם", "שנאמר", "(איוב", "לו,", "לג)", "מקנה", "אף", "על", "עולה"]

abbrev anger2171 (answered proud : Bool) := answered && proud

theorem textualCase (a p : Bool) :
    ((words.drop 0).take 10 = ["ואם", "לחש", "ועלתה", "בידו", "ומגיס", "דעתו", "עליו", "מביא", "אף", "לעולם"]) ∧
    (anger2171 a p = true ↔ a = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 14).take 4 = ["מקנה", "אף", "על", "עולה"]) ∧
    (anger2171 false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PrideAfterAnsweredPrayer
