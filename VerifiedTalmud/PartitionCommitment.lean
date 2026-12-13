import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 20a:14-17. Rabbi Elazar’s separate ruling removes doubt whether his description of the Rabbis’ partitions expressed agreement.
MODEL: Distinguish reporting a view from endorsing it. Assume the second ruling expresses personal judgment.
-/
namespace Talmud.PartitionCommitment
open Catalog

def test (v : Person) (report endorse : Prop) := v=«rabbi-elazar-b-pedat» ∧ report ∧ endorse

theorem underdetermined (r : Prop) (h : r) :
    test «rabbi-elazar-b-pedat» r True ∧ ¬test «rabbi-elazar-b-pedat» r False := by
  simp [test] at * <;> grind

theorem necessity (r e : Prop) (h : r) :
    ¬test «rabbi-elazar-b-pedat» r e ↔ ¬e := by
  simp [test] at * <;> grind

end Talmud.PartitionCommitment
