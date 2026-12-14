import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 75b:8. The discussion distinguishes Rabbi Shimon Shezuri’s permission by whether the live offspring stood on the ground.
MODEL: Within the qualified class, track a docket before and after standing. Compare maternal coverage under his position to its restriction in the first view as explained in the translation.
-/
namespace Talmud.ShezuriGroundDistinction
open Catalog

def test (v : Person) (b s n : Nat) := v=«rabbi-shimon-shezuri» ∧ (n=b+s)

theorem criterion (b s n : Nat) (h : test «rabbi-shimon-shezuri» b s n) :
    n-b=s ∧ (n=b ↔ s=0) := by
  simp [test] at * <;> grind

theorem boundary (b s n k : Nat) (h : test «rabbi-shimon-shezuri» b s n) (q : k≤b) :
    test «rabbi-shimon-shezuri» (b-k) (s+k) n ∧ n-(b-k)=s+k := by
  simp [test] at * <;> grind

end Talmud.ShezuriGroundDistinction
