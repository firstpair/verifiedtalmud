import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 55b:6. Zeira objects to seven dreamless nights. The reply distinguishes dreaming from remembering the content.
MODEL: In one week count nights with remembered dreams and with wholly unremembered dreams as disjoint. Compare testing occurrence against recall alone.
-/
namespace Talmud.UnrememberedDreamWeek
open Catalog

def test (v : Person) (recallOnly : Prop) (known forgotten : Nat) := v=«rav-zera» ∧ known+forgotten≤7 ∧ known=0 ∧ (recallOnly ∨ forgotten=0)

theorem criterion (k f : Nat) :
    test «rav-zera» True k f ∧ ¬test «rav-zera» False k f ↔ k=0 ∧ 1≤f ∧ f≤7 := by
  simp [test] at * <;> grind

theorem boundary (k f : Nat) (_h : k+f≤7) :
    (test «rav-zera» True k f ↔ test «rav-zera» False k f) ↔ k>0 ∨ f=0 := by
  simp [test] at * <;> grind

end Talmud.UnrememberedDreamWeek
