import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 62b:1-3. The restored baraita compares Rabbi Meir and Rabbi Eliezer on the bundle and flask.
MODEL: For carrying one of the two containers compare liability conditional on going out and the presence of fragrance. An exemption is not a ruling of permission.
-/
namespace Talmud.FragrantBundleLiability
open Catalog

def test (v : Person) (g f : Prop) := g ∧ (v=«rabbi-meir» ∨ v=«rabbi-eliezer-b-hyrcanus» ∧ ¬f)

theorem criterion (g f : Prop) :
    (test «rabbi-meir» g f ∧ ¬test «rabbi-eliezer-b-hyrcanus» g f) ↔ g ∧ f := by
  simp [test,«rabbi-meir»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (g f : Prop) (h : test «rabbi-meir» g f) :
    (test «rabbi-eliezer-b-hyrcanus» g f ↔ ¬test «rabbi-eliezer-b-hyrcanus» g (¬f)) ∧ test «rabbi-meir» g (¬f) := by
  simp [test,«rabbi-meir»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.FragrantBundleLiability
