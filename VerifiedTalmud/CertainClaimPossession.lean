import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 12b:8-9. The suggested alignment contrasts priority of a certain claim with retention by the possessor.
MODEL: Test only a claim against uncertainty, assuming an otherwise viable claim. Do not decide whether the later analogy is accepted.
-/
namespace Talmud.CertainClaimPossession
open Catalog

def test (v : Person) (c p : Prop) := v=«rabban-gamliel» ∧ c ∨ v=«rabbi-yehoshua-b-hananyah» ∧ c ∧ ¬p

theorem criterion (c p : Prop) :
    test «rabban-gamliel» c p ∧ ¬test «rabbi-yehoshua-b-hananyah» c p ↔ c ∧ p := by
  simp [test,«rabban-gamliel»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (c p : Prop) (q : test «rabbi-yehoshua-b-hananyah» c p) :
    test «rabban-gamliel» c (¬p) ∧ ¬test «rabbi-yehoshua-b-hananyah» c (¬p) := by
  simp [test,«rabban-gamliel»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.CertainClaimPossession
