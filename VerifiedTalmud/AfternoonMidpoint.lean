import VerifiedTalmud.Catalog

namespace Talmud.AfternoonMidpoint
open Catalog

/- SOURCE: Pesachim 58a:1–8.
MODELING: Time in ticks with u ticks per half hour. A one-hour service is centered in the six-hour afternoon under Joshua ben Levi’s proposed division. Rava’s alternative treats half past six as the earliest time. Compare only these timing constraints. -/

def passes (p : Person) (u start : Nat) :=
  (p=«rabbi-yehoshua-b-levi» ∧ start+2*u+start=36*u) ∨ (p=rava ∧ 13*u≤start)

theorem center (u t : Nat) : passes «rabbi-yehoshua-b-levi» u t ↔ t=17*u := by
  have x : «rabbi-yehoshua-b-levi» ≠ rava := by decide
  simp [passes,x]; omega

theorem earlier (u n : Nat) (h : 0<u) (e : n=13*u ∨ n=15*u) : passes rava u n ∧ ¬passes «rabbi-yehoshua-b-levi» u n := by
  rw [center]
  unfold passes; grind

end Talmud.AfternoonMidpoint
