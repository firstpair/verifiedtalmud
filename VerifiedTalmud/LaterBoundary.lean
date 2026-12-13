import VerifiedTalmud.Catalog

namespace Talmud.LaterBoundary
open Catalog

/- SOURCE: Ketubot 36a:4.
MODELING: Treat Meir’s and Judah’s respective signs for ending refusal as dates on a common scale. The ordering is a hypothesis. -/

def laterBoundary (p : Person) (t : Nat) (early : Nat) (late : Nat) :=
 (p=«rabbi-meir» ∧ (t<early)) ∨ (p=«rabbi-yehudah-b-ilai» ∧ (t<late))

theorem contrast (t : Nat) (early : Nat) (late : Nat) : laterBoundary «rabbi-yehudah-b-ilai» t early late ∧ ¬laterBoundary «rabbi-meir» t early late ↔ early≤t ∧ t<late := by
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold laterBoundary; grind

theorem intersection (t : Nat) (early : Nat) (late : Nat) : early≤late → laterBoundary «rabbi-meir» t early late → laterBoundary «rabbi-yehudah-b-ilai» t early late := by
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold laterBoundary; grind

end Talmud.LaterBoundary
