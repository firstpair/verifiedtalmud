import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 3a:5-7. Rav Aḥa son of Rav Ika accepts Shmuel’s validity for a two-judge court. Rava rejects it.
MODEL: Compare only panels of two or three in these monetary cases. Distinguish validity from procedural approval.
-/
namespace Talmud.TwoJudgeValidity
open Catalog

def test (v : Person) (judges : Nat) := judges=3 ∨ (v=«rav-aha-b-rav-iqa» ∧ judges=2)

theorem gap (j : Nat) :
    (test «rav-aha-b-rav-iqa» j ∧ ¬test «rava» j) ↔ j=2 := by
  simp [test,«rava»,«rav-aha-b-rav-iqa»] at * <;> omega

theorem restore (j : Nat) (h : test «rav-aha-b-rav-iqa» j) :
    test «rava» (j+1) ↔ ¬test «rava» j := by
  simp [test,«rava»,«rav-aha-b-rav-iqa»] at * <;> omega

end Talmud.TwoJudgeValidity
