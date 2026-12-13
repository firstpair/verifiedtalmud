import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 60b:5. Rabbi Yoḥanan explains two per side versus Rabbi Ḥanina’s three with one at the strap.
MODEL: Model only the two symmetric ornamental layouts described, not every permitted arrangement.
-/
namespace Talmud.SandalDecorationCounts
open Catalog

def test (v : Person) (s n t : Nat) := (v=«rabbi-yochanan-b-napacha» ∧ s=2 ∨ v=«rabbi-chanina-b-chama» ∧ s=3) ∧ n=s ∧ t=s+n+1

theorem criterion (a b c x y z : Nat) (h : test «rabbi-yochanan-b-napacha» a b c) (k : test «rabbi-chanina-b-chama» x y z) :
    x=a+1 ∧ y=b+1 ∧ z=c+2 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-chanina-b-chama»] at * <;> grind

theorem boundary (a b c : Nat) :
    test «rabbi-yochanan-b-napacha» a b c ↔ test «rabbi-chanina-b-chama» (a+1) (b+1) (c+2) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-chanina-b-chama»] at * <;> grind

end Talmud.SandalDecorationCounts
