import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 6:1:6. Rabbi Avin bar Hiyya distinguishes Rabbi Meir’s declaration test from Rabbi Yose’s effective acquisition test for abandonment to the poor.
MODEL: Let x be the declaration time and y the first qualifying poor acquisition. A rich claimant acts at t. Model whether abandonment has already taken effect, assuming no intervention and x no later than y.
-/
namespace Talmud.PoorOnlyAcquisitionTime
open Catalog

def test (v : Person) (x y t : Nat) := x≤y ∧ (v=«rabbi-meir» ∧ x≤t ∨ v=«rabbi-yose-b-chalafta» ∧ y≤t)

theorem criterion (x y t : Nat) :
    test «rabbi-meir» x y t ∧ ¬test «rabbi-yose-b-chalafta» x y t ↔ x≤t ∧ t<y := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (x y t n : Nat) (q : test «rabbi-meir» x y t) :
    test «rabbi-yose-b-chalafta» x y (t+n) ↔ y-t≤n := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.PoorOnlyAcquisitionTime
