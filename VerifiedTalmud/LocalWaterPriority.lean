import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 11:1:7. Rabbi Yose ben Halafta elicits a city-first explanation from his son.
MODEL: Model local needs taking precedence in a finite shared resource, with excess available beyond the city. This is a quantitative illustration.
-/
namespace Talmud.LocalWaterPriority
open Catalog

def test (v : Person) (s l x : Nat) := v=«rabbi-yose-b-chalafta» ∧ (x=s-l)

theorem criterion (s l x : Nat) (h : test «rabbi-yose-b-chalafta» s l x) :
    min s l+x=s ∧ (0<x ↔ l<s) := by
  simp [test] at * <;> grind

theorem boundary (s l x y : Nat) (h : test «rabbi-yose-b-chalafta» s l x) :
    test «rabbi-yose-b-chalafta» s (l+y) (x-y) := by
  simp [test] at * <;> grind

end Talmud.LocalWaterPriority
