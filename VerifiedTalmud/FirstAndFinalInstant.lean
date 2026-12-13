import VerifiedTalmud.Catalog

namespace Talmud.FirstAndFinalInstant
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 4:3:2.
MODELING: In Jeremiah's objection compare a right attached at inception with a fine attached at the end. Zeira questions the latter dating. Treat the status change as effective at its timestamp, without deciding entitlement. -/

def initial (start : Nat) (change : Nat) := start<change

def late (p : Person) (finish : Nat) (change : Nat) := p=«rabbi-yirmeyah» ∧ finish<change

theorem separatingInterval (start : Nat) (finish : Nat) (change : Nat) : start≤finish → (¬(initial start change ↔ late «rabbi-yirmeyah» finish change) ↔ start<change ∧ change≤finish) := by
  unfold initial late at *
  grind

theorem observationalLimit (start : Nat) (finish : Nat) (change : Nat) : start<finish → finish<change → initial start change ∧ late «rabbi-yirmeyah» finish change ∧ start≠finish := by
  unfold initial late at *
  grind

end Talmud.FirstAndFinalInstant
