import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 14b:8-9. Abaye distinguishes Rabbi’s half-factor example from a whole permitting factor.
MODEL: Measure each of two intentions in half olive units. Compare pooling without conditions to requiring complete permitting factors for pooling.
-/
namespace Talmud.SplitPermittingFactor
open Catalog

def test (v w : Person) (f : Prop) (x y : Nat) := v=«abaye» ∧ w=«rabi» ∧ (2≤x+y ∧ (f ∨ 2≤x ∨ 2≤y))

theorem criterion (x y : Nat) :
    test «abaye» «rabi» True x y ∧ ¬test «abaye» «rabi» False x y ↔ x=1 ∧ y=1 := by
  simp [test,«abaye»,«rabi»] at * <;> grind

theorem boundary (f : Prop) (x y : Nat) (q : test «abaye» «rabi» f x y) :
    test «abaye» «rabi» False (x+y) 0 ∧ test «abaye» «rabi» f y x := by
  simp [test,«abaye»,«rabi»] at * <;> grind

end Talmud.SplitPermittingFactor
