import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 64b:3-4. Rabbi Meir and Rabbi Yose read elder and younger differently for two groups.
MODEL: Use the four positions described, youngest numbered zero and eldest three. The predicate means included in the restriction.
-/
namespace Talmud.RelativeAgeTerms
open Catalog

def test (v : Person) (rank : Nat) (elder : Bool) := rank≤3 ∧
  (if elder then (if v=«rabbi-meir» then 0<rank else rank=3) else (if v=«rabbi-meir» then rank<3 else rank=0))

theorem middle (r : Nat) (e : Bool) :
    (test «rabbi-meir» r e ∧ ¬test «rabbi-yose-b-chalafta» r e) ↔ r=1 ∨ r=2 := by
  cases e <;> simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] <;> omega

theorem symmetry (r : Nat) (h : r≤3) :
    (test «rabbi-meir» r true ↔ test «rabbi-meir» (3-r) false) ∧ (test «rabbi-yose-b-chalafta» r true ↔ test «rabbi-yose-b-chalafta» (3-r) false) := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> omega

end Talmud.RelativeAgeTerms
