import VerifiedTalmud.Catalog

namespace Talmud.OvenQueue
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 3:4:1–3.
MODELING: Read the first timing table with Gamliel’s simultaneous start and the second with staggered work, as an explicit alignment hypothesis. Assume common heating and baking times for a comparison. The text cautions through Akiva that conditions vary. -/

inductive Slot where | first | second | third | movedLast
open Slot
def simultaneous (p : Person) (heat bake : Nat) (s : Slot) :=
  if p = «rabban-gamliel» then
    match s with
    | first => heat
    | second => 2*heat+bake
    | third => 3*heat+2*bake
    | movedLast => 3*heat+3*bake
  else 0
def staggered (heat bake : Nat) : Slot → Nat
  | first => heat
  | second => heat+bake
  | third => 2*heat+bake
  | movedLast => 2*heat+2*bake

theorem gain (h b : Nat) (s : Slot) :
    simultaneous «rabban-gamliel» h b s = staggered h b s +
      (match s with | first => 0 | second => h | _ => h+b) := by
  cases s <;> simp [simultaneous,staggered] <;> omega

theorem equalWait (h b : Nat) (positive : 0 < h) (s : Slot) :
    simultaneous «rabban-gamliel» h b s = staggered h b s ↔ s = first := by
  cases s <;> simp [simultaneous,staggered] <;> omega

theorem upper (h b limit : Nat) :
    (∀ s, simultaneous «rabban-gamliel» h b s ≤ limit) ↔ 3*(h+b) ≤ limit := by
  constructor
  · intro k
    have := k movedLast
    simp [simultaneous] at this
    omega
  · intro k s
    cases s <;> simp [simultaneous] <;> omega

theorem combinedObservations (h b u v : Nat) :
    (simultaneous «rabban-gamliel» h b second = simultaneous «rabban-gamliel» u v second ∧
      simultaneous «rabban-gamliel» h b third = simultaneous «rabban-gamliel» u v third)
      ↔ h = u ∧ b = v := by
  simp [simultaneous]
  <;> omega

end Talmud.OvenQueue
