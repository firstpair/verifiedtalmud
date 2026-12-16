import VerifiedTalmud.Catalog
/-! 98b:7. Hold the stated worthiness fixed. In the explanation the intervening sin blocks the anticipated miracle. With the obstacle present, either assignment of worthiness gives the same outcome. The passage explicitly affirms worthiness. -/
namespace Talmud.TheCounterfactualSecondEntry
open Catalog

def words : List String := ["אמור", "מעתה", "ראויים", "היו", "ישראל", "לעשות", "להם", "נס", "בביאה", "שניה", "כביאה", "ראשונה", "אלא", "שגרם", "החטא"]

abbrev miracle233 (worthy sin : Bool) := worthy && !sin

theorem textualCase (s : Bool) :
    ((words.drop 2).take 10 = ["ראויים", "היו", "ישראל", "לעשות", "להם", "נס", "בביאה", "שניה", "כביאה", "ראשונה"]) ∧
    (miracle233 true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    ((words.drop 12).take 3 = ["אלא", "שגרם", "החטא"]) ∧
    (miracle233 w true = false ∧ miracle233 w true = miracle233 (!w) true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TheCounterfactualSecondEntry
