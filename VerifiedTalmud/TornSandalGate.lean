import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 12:2:5. Zeira identifies the city gate as the courtyard entrance for a torn sandal.
MODEL: Treat the gate as the last admissible destination of travel under the dispensation. Compare a literal farther threshold.
-/
namespace Talmud.TornSandalGate
open Catalog

def test (v : Person) (s g t : Nat) := v=«rav-zera» ∧ (s≤t ∧ t≤g)

theorem criterion (s g h t : Nat) (q : s≤g) :
    test «rav-zera» s h t ∧ ¬test «rav-zera» s g t ↔ g<t ∧ t≤h := by
  simp [test] at * <;> grind

theorem boundary (s g t u : Nat) (q : test «rav-zera» s g t) (h : t≤u) :
    test «rav-zera» t g u ↔ test «rav-zera» s g u := by
  simp [test] at * <;> grind

end Talmud.TornSandalGate
