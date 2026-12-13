import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 30b:5-7. Rabba asks about two sons. Rava asks whether the firstborn’s double portion applies to designated funds.
MODEL: Compare the equal-share and double-share inheritance branches only. Exclude first use of the whole fund, and leave the applicability to sacred funds unresolved.
-/
namespace Talmud.FirstbornFunds
open Catalog

def splitFund (asker : Person) (first second total : Nat) :=
  total=first+second ∧ first=if asker=«rava» then 2*second else second

theorem shift (a b c d n : Nat) (h : splitFund «rabbah-b-nachmani» a b n) (k : splitFund «rava» c d n) :
    c-a=b-d ∧ 6*(c-a)=n := by
  simp [splitFund,«rava»,«rabbah-b-nachmani»] at *; omega

theorem possible (n : Nat) :
    (∃ a b c d, splitFund «rabbah-b-nachmani» a b n ∧ splitFund «rava» c d n) ↔ n%6=0 := by
  constructor
  · rintro ⟨a,b,c,d,h,k⟩; have s:=shift a b c d n h k; omega
  · intro h; exact ⟨n/2,n/2,2*(n/3),n/3,by simp [splitFund,«rava»,«rabbah-b-nachmani»]; omega⟩

theorem budget (a b c d n cost : Nat)
    (h : splitFund «rabbah-b-nachmani» a b n) (k : splitFund «rava» c d n) :
    (cost≤a ∧ cost≤b ∧ cost≤c ∧ d<cost) ↔ n<3*cost ∧ 2*cost≤n := by
  simp [splitFund,«rava»,«rabbah-b-nachmani»] at *
  omega

end Talmud.FirstbornFunds
