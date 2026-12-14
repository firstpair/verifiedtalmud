import VerifiedTalmud.Catalog

namespace Talmud.RepeatedNames
open Catalog

/- SOURCE: Bava Kamma 92a:19–20.
MODELING: Test Yohanan’s criterion as identifying exactly five. Others counts brothers besides Judah with repeated names. Track the proposed extra candidate without deciding how to answer the objection. -/

def test (p : Person) (number : Nat) := p=«rabbi-yochanan-b-napacha» ∧ number=5

def withJudah (p : Person) (others : Nat) (number : Nat) := p=«judah» ∧ number=others+1

theorem sixthCandidate (others : Nat) (number : Nat) : others=5 → withJudah «judah» others number → number=6 ∧ ¬test «rabbi-yochanan-b-napacha» number := by
  unfold test withJudah at *
  grind

theorem forcedExclusions (others : Nat) (number : Nat) : 5≤others → withJudah «judah» others number → ∀ kept omitted : Nat, test «rabbi-yochanan-b-napacha» kept → number=kept+omitted → 0<omitted ∧ omitted=others-4 := by
  unfold test withJudah at *
  grind

end Talmud.RepeatedNames
