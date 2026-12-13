import VerifiedTalmud.Catalog

namespace Talmud.OliveWhole
open Catalog

/- SOURCE: Chullin 96a:12–13.
MODELING: Judah requires an olive even for the complete item. Contrast the alternative whole-item rationale for a complete item of positive size. -/

def oliveWhole (p : Person) (size : Nat) (olive : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (0<size ∧ size<olive)

theorem criterion (size : Nat) (olive : Nat) (h : oliveWhole «rabbi-yehudah-b-ilai» size olive) : ¬oliveWhole «rabbi-yehudah-b-ilai» (size+1) olive ↔ size+1=olive := by
  unfold oliveWhole at *
  grind

theorem consequence (size : Nat) (olive : Nat) : oliveWhole «rabbi-yehudah-b-ilai» (size+size) (olive+olive) ↔ oliveWhole «rabbi-yehudah-b-ilai» size olive := by
  unfold oliveWhole at *
  grind

end Talmud.OliveWhole
