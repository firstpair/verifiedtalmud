import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 5:2:5. Rabbi Akiva exempts the increment after purchase. Ulla bar Yishmael reports the Sages assigning it to the previous tithe category.
MODEL: Count only additional growth subject to the earlier category. Follow Hebrew Yishmael, not English Israel.
-/
namespace Talmud.ThirdRipeIncrement
open Catalog

def test (v : Person) (growth assessed : Nat) := v=«rabbi-akiva» ∧ assessed=0 ∨ v=«ulla-bar-yishmael» ∧ assessed=growth

theorem criterion (g a b : Nat) (h : test «rabbi-akiva» g a) (k : test «ulla-bar-yishmael» g b) :
    b-a=g ∧ (a=b ↔ g=0) := by
  simp [test,«rabbi-akiva»,«ulla-bar-yishmael»] at * <;> grind

theorem boundary (g a b n : Nat) (h : test «rabbi-akiva» g a) (k : test «ulla-bar-yishmael» g b) :
    (a<n ∧ n≤b) ↔ 0<n ∧ n≤g := by
  simp [test,«rabbi-akiva»,«ulla-bar-yishmael»] at * <;> grind

end Talmud.ThirdRipeIncrement
