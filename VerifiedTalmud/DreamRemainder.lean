import VerifiedTalmud.Catalog

namespace Talmud.DreamRemainder
open Catalog

/- SOURCE: Berakhot 55a:17.
MODELING: For Berekhya’s partial realization case use finitely many components. No claim that every dream has a realized part. -/

def mixed (p : Person) (fulfilled : Nat) (total : Nat) := p=«rabbi-berekhyah» ∧ 0<fulfilled ∧ fulfilled<total

theorem minimumSize (fulfilled : Nat) (total : Nat) : mixed «rabbi-berekhyah» fulfilled total → 2≤total := by
  unfold mixed at *
  grind

theorem complement (fulfilled : Nat) (total : Nat) : mixed «rabbi-berekhyah» fulfilled total ↔ mixed «rabbi-berekhyah» (total-fulfilled) total := by
  unfold mixed at *
  grind

end Talmud.DreamRemainder
