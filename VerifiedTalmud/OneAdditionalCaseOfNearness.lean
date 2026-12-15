import VerifiedTalmud.Catalog
/-! 60b:2. Assume exactly one additional case. Exchanging the two choices preserves this numerical condition. The additional consideration excludes accidental injury and leaves the case of divorce following betrothal. -/
namespace Talmud.OneAdditionalCaseOfNearness
open Catalog

def words : List String := ["א\"ה", "מוכת", "עץ", "נמי", "[רבי]", "קרובה", "אחת", "ולא", "שתים", "ומה", "ראית", "הא", "אתעביד", "בה", "מעשה", "הא", "לא", "אתעביד", "בה", "מעשה"]

abbrev one (betrothed accidental : Bool) := betrothed ≠ accidental
abbrev preferred (betrothed accidental : Bool) := one betrothed accidental ∧ accidental = false

theorem textualCase (b a : Bool) :
    ((words.drop 5).take 4 = ["קרובה", "אחת", "ולא", "שתים"]) ∧
    (one b a ↔ one a b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

theorem consequence (b a : Bool) :
    ((words.drop 9).take 11 = ["ומה", "ראית", "הא", "אתעביד", "בה", "מעשה", "הא", "לא", "אתעביד", "בה", "מעשה"]) ∧
    (preferred b a ↔ b = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

end Talmud.OneAdditionalCaseOfNearness
