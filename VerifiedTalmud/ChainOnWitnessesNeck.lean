import VerifiedTalmud.Catalog
/-! 31a:1–2. Chain on neck. Keep far. -/
namespace Talmud.ChainOnWitnessesNeck
open Catalog

def paragraph1 : List String := ["קולר", "תלוי", "בצואר", "עדים", "תלמוד", "לומר", "מדבר", "שקר", "תרחק"]
def paragraph2 : List String := ["(סימן", "תלת\"א", "תלמי\"ד", "ותל\"ת", "בעל\"י", "חו\"ב", "סמרטו\"ט", "שומ\"ע", "ומטעי\"ם)"]

def words : List String := paragraph1 ++ paragraph2
abbrev far5293 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["קולר", "תלוי", "בצואר", "עדים"]) ∧
    (far5293 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["מדבר", "שקר", "תרחק"]) ∧
    (far5293 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChainOnWitnessesNeck
