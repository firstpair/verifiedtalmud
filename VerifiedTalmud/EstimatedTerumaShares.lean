import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 61a:11-13. Where the agent does not know the owner’s intention the passage contrasts the medium share with both ten-step denominator changes.
MODEL: For totals divisible by 40, 50 and 60 compare exact integral shares at the three stated rates. The passage permits estimation here and distinguishes a mistaken animal tithe.
-/
namespace Talmud.EstimatedTerumaShares
open Catalog

def test (t g m s : Nat) := 40*g=t ∧ 50*m=t ∧ 60*s=t

theorem criterion (t g m s : Nat) (q : test t g m s) :
    g≥m ∧ m≥s ∧ 2*(g-m)=3*(m-s) := by
  simp [test] at * <;> grind

theorem boundary (t g m s : Nat) (q : test t g m s) (p : 0<t) :
    600≤t ∧ 0<m-s ∧ g-m>m-s := by
  simp [test] at * <;> grind

end Talmud.EstimatedTerumaShares
