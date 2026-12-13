import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 5:1:5. Rabbi Elazar reports in Rabbi Nisa’s name that the later assets are excluded for damage from the father’s pit during his life.
MODEL: Compare the maximum recoverable from present assets to the hypothetical maximum including prospective assets, with all values in common units.
-/
namespace Talmud.InheritanceLevyCeiling
open Catalog

def test (v : Person) (d p l c : Nat) := v=«rabbi-elazar-b-pedat» ∧ (c=min d p ∧ c≤min d (p+l))

theorem criterion (d p l c : Nat) (h : test «rabbi-elazar-b-pedat» d p l c) :
    c<min d (p+l) ↔ p<d ∧ 0<l := by
  simp [test] at * <;> grind

theorem boundary (d p l c : Nat) (h : test «rabbi-elazar-b-pedat» d p l c) :
    min d (p+l)-c=min l (d-p) := by
  simp [test] at * <;> grind

end Talmud.InheritanceLevyCeiling
