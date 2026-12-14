import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 5b:4. Rabbi Yehuda’s position is tested for whether one tribe can implicate others under the high court’s ruling.
MODEL: Assume twelve tribes. Compare requiring a strict majority with any positive participation. Intermediate numbers interpolate the two stated alternatives, without deciding the dilemma.
-/
namespace Talmud.TribalMajorityDilemma
open Catalog

def test (v : Person) (m : Prop) (t : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (t≤12 ∧ (m ∧ 12<2*t ∨ ¬m ∧ 0<t))

theorem criterion (t : Nat) :
    test «rabbi-yehudah-b-ilai» False t ∧ ¬test «rabbi-yehudah-b-ilai» True t ↔ 1≤t ∧ t≤6 := by
  simp [test] at * <;> grind

theorem boundary (t k : Nat) (h : test «rabbi-yehudah-b-ilai» False t) (_q : ¬test «rabbi-yehudah-b-ilai» True t) :
    test «rabbi-yehudah-b-ilai» True (t+k) ↔ 7-t≤k ∧ k≤12-t := by
  simp [test] at * <;> grind

end Talmud.TribalMajorityDilemma
