import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 121b:1-2. Rabbi Simlai brings the disputed blessing to the study house, which assigns both to the father.
MODEL: Compare the resolved allocation with the proposed benefit-based alternative. Count independent ceremonies.
-/
namespace Talmud.RedemptionBlessings
open Catalog

def test (v : Person) (fatherCases priestCases : Nat) := if v=«rabbi-simlai» then 2*fatherCases+priestCases else 0

theorem recover (a b n f : Nat) (h : n=a+b) (k : test «rabbi-simlai» a b=f) :
    a=f-n ∧ b=2*n-f := by
  simp [test] at * <;> omega

theorem resolution (a b : Nat) :
    test «rabbi-simlai» a b=2*(a+b) ↔ b=0 := by
  simp [test] at * <;> omega

end Talmud.RedemptionBlessings
