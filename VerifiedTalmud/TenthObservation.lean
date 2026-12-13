import VerifiedTalmud.Catalog

namespace Talmud.TenthObservation
open Catalog

/- SOURCE: Sanhedrin 87a:14–15.
MODELING: Restrict to days nine to eleven. Yohanan groups ten with nine and Reish Lakish groups ten with eleven. Model the need for observation. -/

def tenthObservation (p : Person) (day : Nat) :=
 (p=«rabbi-yochanan-b-napacha» ∧ (day=9 ∨ day=10)) ∨ (p=«rabbi-shimon-b-lakish» ∧ (day=9))

theorem contrast (day : Nat) : tenthObservation «rabbi-yochanan-b-napacha» day ∧ ¬tenthObservation «rabbi-shimon-b-lakish» day ↔ day=10 := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold tenthObservation; grind

theorem intersection (day : Nat) : (9≤day ∧ day≤11) → (¬tenthObservation «rabbi-yochanan-b-napacha» day ∧ ¬tenthObservation «rabbi-shimon-b-lakish» day ↔ day=11) := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold tenthObservation; grind

end Talmud.TenthObservation
