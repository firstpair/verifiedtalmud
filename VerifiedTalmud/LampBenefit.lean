import VerifiedTalmud.Catalog

namespace Talmud.LampBenefit
open Catalog

/- SOURCE: Jerusalem Terumot 11:5:8.
MODELING: Separate the continuing lamp in the accounts example
from the question of filling a new lamp for the departing worker.
Represent the anonymous justification by its stated counterfactual.
Do not infer the worker’s obligations after reaching home. -/

def benefit (worker employer : Person) (comes : Bool → Prop) :=
  worker = «rebbi-hanania-from-akhbar» ∧ employer = «rebbi-hiyya-the-sepphorean» ∧
  comes true ∧ ¬ comes false

theorem observationInsufficient :
    ∃ a b : Bool → Prop, a true ∧ b true ∧
      benefit «rebbi-hanania-from-akhbar» «rebbi-hiyya-the-sepphorean» a ∧
      ¬ benefit «rebbi-hanania-from-akhbar» «rebbi-hiyya-the-sepphorean» b := by
  exact ⟨fun x => x = true,fun _ => True,rfl,trivial,⟨rfl,rfl,rfl,by decide⟩,
    fun h => h.2.2.2 trivial⟩

theorem dependency (a : Bool → Prop) :
    benefit «rebbi-hanania-from-akhbar» «rebbi-hiyya-the-sepphorean» a ↔
      ∀ lamp, a lamp ↔ lamp = true := by
  constructor
  · intro h lamp
    cases lamp <;> simp [h.2.2.1,h.2.2.2]
  · intro h
    exact ⟨rfl,rfl,(h true).mpr rfl,fun n => Bool.noConfusion ((h false).mp n)⟩

theorem parallelMotives (a b : Bool → Prop)
    (ha : benefit «rebbi-hanania-from-akhbar» «rebbi-hiyya-the-sepphorean» a) :
    benefit «rebbi-hanania-from-akhbar» «rebbi-hiyya-the-sepphorean»
      (fun l => a l ∨ b l) ↔ ¬ b false := by
  unfold benefit at *
  grind

def stillBurning (left endTime t : Nat) := left ≤ t ∧ t < endTime

theorem noTimingTest (left endTime : Nat) :
    ¬ ∃ rule : (Nat → Prop) → Prop, ∀ a : Bool → Prop, a true →
      (rule (stillBurning left endTime) ↔
        benefit «rebbi-hanania-from-akhbar» «rebbi-hiyya-the-sepphorean» a) := by
  rintro ⟨_,k⟩
  obtain ⟨a,b,ha,hb,p,q⟩ := observationInsufficient
  exact q ((k b hb).mp ((k a ha).mpr p))

end Talmud.LampBenefit
