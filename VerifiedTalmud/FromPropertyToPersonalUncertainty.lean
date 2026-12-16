import VerifiedTalmud.Catalog
/-! 19a:1. The argument begun on 18b attributes the premise to Rabbi Eliezer. The flags indicate accepting uncertainty for possessions and for personal naziriteship. This one-way argument for leniency would fail if the person accepted uncertain personal status while refusing uncertainty about possessions. -/
namespace Talmud.FromPropertyToPersonalUncertainty
open Catalog

def words : List String := ["כל", "שכן", "דלא", "מעייל", "לספיקא"]

abbrev inference745 (property self : Bool) := property = false → self = false

theorem textualCase (s : Bool) :
    ((words.drop 0).take 5 = ["כל", "שכן", "דלא", "מעייל", "לספיקא"]) ∧
    (inference745 false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p s : Bool) :
    ((words.drop 0).take 5 = ["כל", "שכן", "דלא", "מעייל", "לספיקא"]) ∧
    (¬ inference745 p s ↔ p = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.FromPropertyToPersonalUncertainty
