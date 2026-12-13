import VerifiedTalmud.Catalog

namespace Talmud.NursingInterval
open Catalog

/- SOURCE: Niddah 9a:8–10.
MODELING: Use completed months for the ritual time rule in the baraita. Nursing continuity and the first twenty-four months are independent tests. Judah represents the shared view with Yose and Simeon. -/

def presentOnly (p : Person) (nursing : Prop) (months : Nat) :=
 (p=«rabbi-meir» ∧ (nursing)) ∨ (p=«rabbi-yehudah-b-ilai» ∧ (months<24))

theorem contrast (nursing : Prop) (months : Nat) : presentOnly «rabbi-yehudah-b-ilai» nursing months ∧ ¬presentOnly «rabbi-meir» nursing months ↔ ¬nursing ∧ months<24 := by
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold presentOnly; grind

theorem intersection (nursing : Prop) (months : Nat) : presentOnly «rabbi-meir» nursing months ∧ ¬presentOnly «rabbi-yehudah-b-ilai» nursing months ↔ nursing ∧ 24≤months := by
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold presentOnly; grind

end Talmud.NursingInterval
