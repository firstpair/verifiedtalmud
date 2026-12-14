import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 108b:9. Rabbi Yohanan reads the light of Noah’s ark as a comparison to midday.
MODEL: Use a hypothetical additive threshold for gem illumination rather than a claim about physical light. Test whether each source is necessary for the specified brightness.
-/
namespace Talmud.ArkNoonSimile
open Catalog

def test (v w : Person) (x y t : Nat) := v=«rabbi-yochanan-b-napacha» ∧ w=«noah» ∧ (t≤x+y)

theorem criterion (x y t : Nat) (h : test «rabbi-yochanan-b-napacha» «noah» x y t) :
    ¬test «rabbi-yochanan-b-napacha» «noah» x 0 t ∧ ¬test «rabbi-yochanan-b-napacha» «noah» 0 y t ↔ max x y<t ∧ 0<x ∧ 0<y := by
  simp [test,«rabbi-yochanan-b-napacha»,«noah»] at * <;> grind

theorem boundary (x y t k : Nat) (h : test «rabbi-yochanan-b-napacha» «noah» x y t) (q : k≤x) :
    test «rabbi-yochanan-b-napacha» «noah» (x-k) y t ↔ k≤x+y-t := by
  simp [test,«rabbi-yochanan-b-napacha»,«noah»] at * <;> grind

end Talmud.ArkNoonSimile
