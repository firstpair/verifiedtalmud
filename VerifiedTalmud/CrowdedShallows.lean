import VerifiedTalmud.Catalog

namespace Talmud.CrowdedShallows
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 11:4:1–3.
MODELING: Hold the four-cubit transfer fixed. Phineas includes occasional public use under crowding. Depth is in whole handbreadths. -/

def applies (p : Person) (n : Nat) (regular crowded : Prop) := p=«rabbi-pinchas» ∧ n<10 ∧ (regular ∨ crowded)

theorem gap (n : Nat) (r : Prop) : applies «rabbi-pinchas» n r True ∧ ¬applies «rabbi-pinchas» n r False ↔ n<10 ∧ ¬r := by
  unfold applies at *
  grind

theorem edge (n : Nat) (a b : Prop) : applies «rabbi-pinchas» n a b ∧ ¬applies «rabbi-pinchas» (n+1) a b ↔ n=9 ∧ (a ∨ b) := by
  unfold applies at *
  grind

end Talmud.CrowdedShallows
