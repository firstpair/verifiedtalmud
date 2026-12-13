import VerifiedTalmud.Catalog

namespace Talmud.MixedTitle
open Catalog

/- SOURCE: Bekhorot 3b:10.
MODELING: Compare Rava’s response to the convert with the Judah rule he declines. Hold unrelated prerequisites for firstborn status fixed. Treat shares as units of ownership, excluding pure gentile ownership. -/

def attached (p : Person) (israel : Nat) (other : Nat) :=
 (p=rava ∧ (0<israel ∧ other=0)) ∨ (p=«rabbi-yehudah-b-ilai» ∧ (0<israel))

theorem contrast (israel : Nat) (other : Nat) : attached «rabbi-yehudah-b-ilai» israel other ∧ ¬attached rava israel other ↔ 0<israel ∧ 0<other := by
  have ne : rava ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold attached; grind

theorem intersection (israel : Nat) (other : Nat) : 0<israel → (attached rava (israel+other) 0 ∧ attached «rabbi-yehudah-b-ilai» (israel+other) 0) := by
  have ne : rava ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold attached; grind

end Talmud.MixedTitle
