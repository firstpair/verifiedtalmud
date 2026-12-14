import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 79a:6. Rava distinguishes bridging the width from narrowing the ditch along its length.
MODEL: Use discrete width units with four handbreadths represented by a positive parameter. In a qualifying ditch the lengthwise plank must bring the residual width strictly below that threshold.
-/
namespace Talmud.DitchOrientationThreshold
open Catalog

def test (v : Person) (l : Prop) (d p t : Nat) := v=«rava» ∧ (0<t ∧ t≤d ∧ (l ∧ d-p<t ∨ ¬l ∧ t≤p))

theorem criterion (d p t : Nat) (h : 0<t) (q : t≤d) :
    test «rava» True d p t ↔ d-t<p := by
  simp [test] at * <;> grind

theorem boundary (p t : Nat) (h : 0<t) :
    test «rava» True t p t ∧ ¬test «rava» False t p t ↔ 0<p ∧ p<t := by
  simp [test] at * <;> grind

end Talmud.DitchOrientationThreshold
