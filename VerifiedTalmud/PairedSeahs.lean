import VerifiedTalmud.Catalog

namespace Talmud.PairedSeahs
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 4:2:1.
MODELING: Each independent instance is Meir’s stated one-seah gift to each recipient followed by eight additional seahs. Arithmetic replication assumes separate bins meeting those conditions. The Sages’ computation is left open. -/

def batches (p : Person) (n levite poor food : Nat) :=
  p = «rabbi-meir» ∧ levite=n ∧ poor=n ∧ food=8*n

theorem invariant (n a b c : Nat) (h : batches «rabbi-meir» n a b c) :
    a+b+c=10*n ∧ c=4*(a+b) := by
  simp [batches] at h
  omega

theorem capacity (l r stock n : Nat) :
    (∃ a b c, batches «rabbi-meir» n a b c ∧ a ≤ l ∧ b ≤ r ∧ a+b+c ≤ stock) ↔
    n ≤ min l r ∧ 10*n ≤ stock := by
  constructor
  · rintro ⟨a,b,c,h,x,y,z⟩
    simp [batches] at h
    omega
  · intro h
    exact ⟨n,n,8*n,by simp [batches]; omega⟩

theorem determine (n m a b c d e f : Nat)
    (x : batches «rabbi-meir» n a b c) (y : batches «rabbi-meir» m d e f)
    (total : a+b+c=d+e+f) : a=d ∧ b=e ∧ c=f := by
  simp [batches] at x y
  omega

end Talmud.PairedSeahs
