import VerifiedTalmud.Catalog

namespace Talmud.AlleyBalance
open Catalog

/- SOURCE: Eruvin 5b:1–5.
MODELING: Generalize the majority argument to a protrusion of width w in an opening at least that wide. Test only the strict predominance of solid over open, leaving equality outside that argument. -/

def wins (p : Person) (w total : Nat) :=
  p=«rav-huna-b-r-yehoshua» ∧ total-w<w

theorem threshold (w t : Nat) : wins «rav-huna-b-r-yehoshua» w t ↔ t<2*w := by
  simp [wins]; omega

theorem edge (t : Nat) : (wins «rav-huna-b-r-yehoshua» 4 t ∧ ¬wins «rav-huna-b-r-yehoshua» 4 (t+1)) ↔ t=7 := by
  rw [threshold,threshold]; omega

end Talmud.AlleyBalance
