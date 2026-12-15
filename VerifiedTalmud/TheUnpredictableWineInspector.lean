import VerifiedTalmud.Catalog
/-! 61b:7. Consider visiting supervision alone. The objection treats set times as predictable. Require an appointed visitor whose times are not fixed. -/
namespace Talmud.TheUnpredictableWineInspector
open Catalog

def words : List String := ["ממונה", "בא", "לקיצין", "גריעותא", "הוא", "אלא", "עד", "שיבא", "ממונה", "שאינו", "בא", "לקיצין:"]

abbrev predictable (fixed : Bool) := fixed
abbrev corrected (appointed fixed : Bool) := appointed && !predictable fixed

theorem textualCase (a : Bool) :
    ((words.drop 0).take 5 = ["ממונה", "בא", "לקיצין", "גריעותא", "הוא"]) ∧
    (corrected a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a f : Bool) :
    ((words.drop 5).take 7 = ["אלא", "עד", "שיבא", "ממונה", "שאינו", "בא", "לקיצין:"]) ∧
    (corrected a f = true ↔ a = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases f <;> decide

end Talmud.TheUnpredictableWineInspector
