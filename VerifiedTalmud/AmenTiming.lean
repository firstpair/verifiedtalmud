import VerifiedTalmud.Catalog

namespace Talmud.AmenTiming
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 3:2:4.
MODELING: Use Phineas’s two amen deadlines with a strict finish-before convention. Assume a common clock but no fixed duration. -/

def fits (p : Person) (sabbath : Bool) (holy hears endTime : Nat) := p=«rabbi-pinchas» ∧ endTime < (if sabbath then holy else hears)

theorem joint (a b e : Nat) : fits «rabbi-pinchas» true a b e ∧ fits «rabbi-pinchas» false a b e ↔ e<min a b := by
  simp [fits]; omega

theorem gap (a b e : Nat) : fits «rabbi-pinchas» false a b e ∧ ¬fits «rabbi-pinchas» true a b e ↔ a≤e ∧ e<b := by
  simp [fits]; omega

end Talmud.AmenTiming
