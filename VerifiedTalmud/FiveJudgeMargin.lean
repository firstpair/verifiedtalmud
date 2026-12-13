import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 1:1:5. Rabbi Abbahu asks about Rabbi’s five judges, followed by a two-vote requirement and an odd court.
MODEL: Use a nonempty minority and a margin of at least two. Model an odd court by totals of twice a natural number plus one.
-/
namespace Talmud.FiveJudgeMargin
open Catalog

def test (v : Person) (a b : Nat) := v=«rabbi-abahu» ∧ (0<b ∧ b+2≤a ∧ (∃ k : Nat, a+b=2*k+1))

theorem criterion (a b : Nat) (q : test «rabbi-abahu» a b) :
    5≤a+b ∧ b+3≤a := by
  obtain ⟨_,h,q,k,r⟩ := q
  omega

theorem boundary (a b : Nat) :
    test «rabbi-abahu» a b ∧ a+b=5 ↔ a=4 ∧ b=1 := by
  constructor
  · rintro ⟨⟨_,h,q,k,r⟩,s⟩
    omega
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨rfl,by decide,by decide,2,rfl⟩,rfl⟩

end Talmud.FiveJudgeMargin
