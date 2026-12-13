import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 105a:15. Rav Naḥman contrasts the first refusal with the later permission to Balaam.
MODEL: Test a single switch from refusal to permission as a reconstruction of the sequence, without making persistence a universal cause.
-/
namespace Talmud.BalaamPermissionShift
open Catalog

def test (v : Person) (traveler : Person) (first second switchAt : Nat) := v=«rav-nachman-b-yaakov» ∧ traveler=«balaam» ∧ first<switchAt ∧ switchAt≤second

theorem criterion (f s : Nat) :
    (∃ t, test «rav-nachman-b-yaakov» «balaam» f s t) ↔ f<s := by
  constructor
  · rintro ⟨t,_,_,h,k⟩
    omega
  · intro h
    exact ⟨s,rfl,rfl,by omega⟩

theorem boundary (f s t : Nat) (_h : test «rav-nachman-b-yaakov» «balaam» f s t) :
    (¬test «rav-nachman-b-yaakov» «balaam» f s (t+1) ∧ ¬test «rav-nachman-b-yaakov» «balaam» f s (t-1)) ↔ s=f+1 := by
  simp [test,«rav-nachman-b-yaakov»,«balaam»] at * <;> grind

end Talmud.BalaamPermissionShift
