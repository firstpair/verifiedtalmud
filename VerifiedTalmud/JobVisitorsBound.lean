import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 16b:4. Job’s three friends arrive together from places pairwise three hundred parasangs apart.
MODEL: Assume each pair of journeys via the common gate is at least the direct distance. No speed, route or starting time is asserted.
-/
namespace Talmud.JobVisitorsBound
open Catalog

def test (v : Person) (other : Person) (left right : Nat) := ((v=«sophar-the-naamite» ∧ other=«eliphaz-(friend-of-job)») ∨ (v=«eliphaz-(friend-of-job)» ∧ other=«bildad») ∨ (v=«bildad» ∧ other=«sophar-the-naamite»)) ∧ 300≤left+right

theorem criterion (z e b : Nat) (h : test «sophar-the-naamite» «eliphaz-(friend-of-job)» z e) (k : test «eliphaz-(friend-of-job)» «bildad» e b) (m : test «bildad» «sophar-the-naamite» b z) :
    450≤z+e+b := by
  simp [test,«sophar-the-naamite»,«eliphaz-(friend-of-job)»,«bildad»] at * <;> grind

theorem boundary (z e b : Nat) (h : test «sophar-the-naamite» «eliphaz-(friend-of-job)» z e) (k : test «eliphaz-(friend-of-job)» «bildad» e b) (m : test «bildad» «sophar-the-naamite» b z) :
    z+e+b=450 ↔ z=150 ∧ e=150 ∧ b=150 := by
  simp [test,«sophar-the-naamite»,«eliphaz-(friend-of-job)»,«bildad»] at * <;> grind

end Talmud.JobVisitorsBound
