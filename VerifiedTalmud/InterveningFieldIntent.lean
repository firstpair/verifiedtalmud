import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:5:11. Rav Ḥisda requires intent for the middle when extending possession between extremes of a convert’s estate. The passage raises an objection.
MODEL: Test the necessary intent condition only. Model a row of parcels by inclusive endpoints and a contiguous block of intentions. No sufficiency for actual acquisition.
-/
namespace Talmud.InterveningFieldIntent
open Catalog

def test (v : Person) (first last low high : Nat) := v=«rav-chisda» ∧ first≤last ∧ low≤first ∧ last≤high

theorem criterion (a b l h x : Nat) (k : test «rav-chisda» a b l h) (p : a≤x) (q : x≤b) :
    test «rav-chisda» a x l h ∧ test «rav-chisda» x b l h ∧ l≤x ∧ x≤h := by
  simp [test] at * <;> grind

theorem boundary (a b c l h : Nat) (p : a≤b) (q : b≤c) :
    test «rav-chisda» a c l h ↔ test «rav-chisda» a b l h ∧ test «rav-chisda» b c l h := by
  simp [test] at * <;> grind

end Talmud.InterveningFieldIntent
