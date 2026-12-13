import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 10b:8-9. Rabban Shimon ben Gamliel escalates from three judges to five and then seven by successive majorities.
MODEL: Use affirmative votes at the first two stages. Reaching seven is distinct from the eventual decision.
-/
namespace Talmud.IntercalationEscalation
open Catalog

def test (v : Person) (opening debate : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ opening≤3 ∧ debate≤5 ∧ opening>3-opening ∧ debate>5-debate

theorem criterion (o d : Nat) (h : test «rabban-shimon-b-gamliel-(ii)» o d) :
    5≤o+d ∧ (o+d=5 ↔ o=2 ∧ d=3) := by
  simp [test] at * <;> grind

theorem boundary (o d : Nat) (h : o≤3) (k : d≤5) (x : 6<o+d) :
    test «rabban-shimon-b-gamliel-(ii)» o d := by
  simp [test] at * <;> grind

end Talmud.IntercalationEscalation
