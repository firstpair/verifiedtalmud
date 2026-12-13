import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 4:8:8. Yose's report before Akiva of a partly sacred bundle.
MODEL: equal bundles in half units. The hundredfold amount is one
condition. The reply distinguishes objection to mixing from actual mixing.
-/
namespace Talmud.BundleDilution
open Catalog

def quantity (ordinary sacredHalf : Nat) := 100*sacredHalf ≤ 2*ordinary
def instanceCase (reporter hearer : Person) (n h : Nat) :=
  reporter = «rabbi-yose-b-chalafta» ∧ hearer = «rabbi-akiva» ∧ n=50 ∧ h=1

theorem tight (n h : Nat) (r : instanceCase «rabbi-yose-b-chalafta» «rabbi-akiva» n h) :
    quantity n h ∧ ¬quantity (n-1) h ∧ ¬quantity n (h+1) := by
  unfold instanceCase at r
  unfold quantity
  omega

theorem repetitions (n h k : Nat)
    (r : instanceCase «rabbi-yose-b-chalafta» «rabbi-akiva» n h) :
    quantity (k*n) (k*h) ∧ (k>0 → ¬quantity (k*n-1) (k*h)) := by
  rw [r.2.2.1,r.2.2.2]
  unfold quantity
  omega

theorem counterexample (n h : Nat)
    (r : instanceCase «rabbi-yose-b-chalafta» «rabbi-akiva» n h) :
    ∃ mixed resents : Prop, (quantity n h ∧ ¬resents) ∧ ¬(quantity n h ∧ mixed) := by
  exact ⟨False,False,⟨(tight n h r).1,id⟩,fun p => p.2⟩

end Talmud.BundleDilution
