import VerifiedTalmud.Catalog

namespace Talmud.VowSunset
open Catalog

/- SOURCE: Nedarim 76b:3–8.
MODELING: Compare the full period of Yose son of Judah with Joshua ben Levi’s rejection of the pair. Use twenty-four equal ticks and exclude the ending instant. -/

def inTime (p : Person) heard (elapsed : Nat) :=
 (p=«rabbi-yose-b-yehudah» ∧ (elapsed<24)) ∨ (p=«rabbi-yehoshua-b-levi» ∧ (heard+elapsed<24))

theorem contrast heard (elapsed : Nat) : inTime «rabbi-yose-b-yehudah» heard elapsed ∧ ¬inTime «rabbi-yehoshua-b-levi» heard elapsed ↔ 24≤heard+elapsed ∧ elapsed<24 := by
  have ne : «rabbi-yose-b-yehudah» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold inTime; grind

theorem intersection heard (elapsed : Nat) : inTime «rabbi-yose-b-yehudah» heard elapsed ∧ inTime «rabbi-yehoshua-b-levi» heard elapsed ↔ heard+elapsed<24 := by
  have ne : «rabbi-yose-b-yehudah» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold inTime; grind

end Talmud.VowSunset
