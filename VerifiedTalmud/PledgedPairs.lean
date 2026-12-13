import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 116a:3-4. The baraitot supporting Yehuda distinguish the two components of a pair despite one joint task.
MODEL: Count separate violations for independent instances involving either a whole pair or a single component. No further general charge.
-/
namespace Talmud.PledgedPairs
open Catalog

def count (v : Person) (pairs singles : Nat) :=
  if v=«rav-yehudah-b-yechezkel» then 2*pairs+singles else pairs+singles

theorem recover (p s n : Nat) (h : p+s=n) :
    count «rav-yehudah-b-yechezkel» p s-n=p ∧ 2*n-count «rav-yehudah-b-yechezkel» p s=s := by
  simp [count]; omega

theorem range (n k : Nat) :
    (∃ p s, p+s=n ∧ count «rav-yehudah-b-yechezkel» p s=k) ↔ n≤k ∧ k≤2*n := by
  constructor
  · rintro ⟨p,s,h,m⟩; simp [count] at m; omega
  · intro h; exact ⟨k-n,2*n-k,by simp [count]; omega⟩

end Talmud.PledgedPairs
