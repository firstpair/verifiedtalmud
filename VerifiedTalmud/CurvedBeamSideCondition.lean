import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 1:5:3. The second report in Rabbi Zeira’s name requires a side curvature that does not obstruct the alley.
MODEL: Follow the supplied wording אין בין זו לזו שלשה and its translation literally for the obstructing gap. Treat three as the cutoff, without importing another construction or deciding the attribution dispute.
-/
namespace Talmud.CurvedBeamSideCondition
open Catalog

def test (v : Person) (s : Prop) (g : Nat) := v=«rav-zera» ∧ (s ∧ ¬(g<3))

theorem criterion (s : Prop) (g k : Nat) :
    test «rav-zera» s (g+k) ∧ ¬test «rav-zera» s g ↔ s ∧ g<3 ∧ 3-g≤k := by
  simp [test] at * <;> grind

theorem boundary (s : Prop) (g k : Nat) (q : test «rav-zera» s g) :
    ¬test «rav-zera» s (g-k) ↔ g-3<k := by
  simp [test] at * <;> grind

end Talmud.CurvedBeamSideCondition
