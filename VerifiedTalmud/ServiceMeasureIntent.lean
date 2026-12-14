import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 88a:10-11. Rabbi Yohanan and Rabbi Yose allow incremental sanctification with intent to complete the measure.
MODEL: Assume an otherwise proper vessel with positive contents at or below capacity.
-/
namespace Talmud.ServiceMeasureIntent
open Catalog

def test (v w : Person) (i : Prop) (x c : Nat) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-yose-b-chalafta» ∧ (0<x ∧ x≤c ∧ (i ∨ x=c))

theorem criterion (x c : Nat) :
    test «rabbi-yochanan-b-napacha» «rabbi-yose-b-chalafta» True x c ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-yose-b-chalafta» False x c ↔ 0<x ∧ x<c := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (x c d : Nat) (q : test «rabbi-yochanan-b-napacha» «rabbi-yose-b-chalafta» True x c) :
    test «rabbi-yochanan-b-napacha» «rabbi-yose-b-chalafta» False (x+d) c ↔ d=c-x := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.ServiceMeasureIntent
