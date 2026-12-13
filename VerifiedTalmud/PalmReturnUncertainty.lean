import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 4a:12-13. Abaye distinguishes wind return from walking around a palm, then Rav Ashi asks whether settling is required.
MODEL: Separate the first return from additional oscillation. Compare the two possible minimum durations without choosing between them.
-/
namespace Talmud.PalmReturnUncertainty
open Catalog

def test (v w : Person) (r : Prop) (x y t : Nat) := v=«abaye» ∧ w=«rav-ashi» ∧ (x≤t ∧ (r → x+y≤t))

theorem criterion (x y t : Nat) :
    test «abaye» «rav-ashi» False x y t ∧ ¬test «abaye» «rav-ashi» True x y t ↔ x≤t ∧ t-x<y := by
  simp [test,«abaye»,«rav-ashi»] at * <;> grind

theorem boundary (x y t : Nat) (q : test «abaye» «rav-ashi» False x y t) :
    test «abaye» «rav-ashi» True x y (t+(x+y-t)) ∧ (test «abaye» «rav-ashi» True x y t ↔ x+y-t=0) := by
  simp [test,«abaye»,«rav-ashi»] at * <;> grind

end Talmud.PalmReturnUncertainty
