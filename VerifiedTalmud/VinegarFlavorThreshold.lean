import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 66a:6-7. Abaye tests vinegar and leaven by flavor despite shared names.
MODEL: Assume a positive forbidden component, with different flavors requiring perceptible transfer, same flavor forbidden even below that threshold.
-/
namespace Talmud.VinegarFlavorThreshold
open Catalog

def test (v : Person) (d : Prop) (x t : Nat) := v=«abaye» ∧ (0<x ∧ (¬d ∨ t≤x))

theorem criterion (x t : Nat) :
    test «abaye» False x t ∧ ¬test «abaye» True x t ↔ 0<x ∧ x<t := by
  simp [test] at * <;> grind

theorem boundary (x t k : Nat) (q : test «abaye» False x t) :
    test «abaye» True (x+k) t ↔ t-x≤k := by
  simp [test] at * <;> grind

end Talmud.VinegarFlavorThreshold
