import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 50b:2-3. The pious man’s reversal contrasts private title with continued use of the public way.
MODEL: Assume the sale ends ownership but leaves access to the road unchanged. Place the original act before sale and the later stumble after it. Track only the temporal irony.
-/
namespace Talmud.SoldFieldContinuingExposure
open Catalog

def test (a s t : Nat) := a<s ∧ s<t

theorem criterion (a s t : Nat) (h : test a s t) :
    t-a=(s-a)+(t-s) ∧ 2≤t-a := by
  simp [test] at * <;> grind

theorem boundary (a s t d : Nat) (h : test a s t) :
    test a (s+d) t ↔ d<t-s := by
  simp [test] at * <;> grind

end Talmud.SoldFieldContinuingExposure
