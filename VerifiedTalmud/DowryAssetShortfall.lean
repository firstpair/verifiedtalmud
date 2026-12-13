import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 68a:11. The Gemara challenges the assumption that an earlier generous provision can simply be repeated after impoverishment.
MODEL: Let a denote present available assets and p the previous provision. Test financial feasibility only, allowing an external supplement s to measure the deficit.
-/
namespace Talmud.DowryAssetShortfall
open Catalog

def test (a p s : Nat) := p≤a+s

theorem criterion (a p s : Nat) :
    ¬test a p 0 ∧ test a p s ↔ a<p ∧ p-a≤s := by
  simp [test] at * <;> omega

theorem boundary (a p s : Nat) (h : ¬test a p 0) :
    (test a p s ∧ ¬test a p (s-1)) ↔ s=p-a := by
  simp [test] at * <;> omega

end Talmud.DowryAssetShortfall
