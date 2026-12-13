import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 30b:5-7. Rav distinguishes betrothal with refuse of a condemned ox from refuse of an idolatrous calf.
MODEL: Apply the verse-based explanation. The broad ban includes derivatives and the narrower one is confined to flesh. Require independent minimum value. The test addresses this impediment only.
-/
namespace Talmud.DerivedMaterialRights
open Catalog

def test (v : Person) (a f : Prop) (x : Nat) := v=«rav» ∧ (1≤x ∧ ¬a ∧ ¬f)

theorem criterion (f : Prop) (x : Nat) :
    test «rav» False f x ∧ ¬test «rav» True f x ↔ 0<x ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (a f : Prop) (x y : Nat) (h : test «rav» a f (x+y)) (q : ¬test «rav» a f x) :
    x=0 ∧ test «rav» a f y := by
  simp [test] at * <;> grind

end Talmud.DerivedMaterialRights
