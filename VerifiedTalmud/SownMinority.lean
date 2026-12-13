import VerifiedTalmud.Catalog

namespace Talmud.SownMinority
open Catalog

/- SOURCE: Eruvin 24a:2–4.
MODELING: Compare the two transmissions of Huna son of Joshua with the sown portion strictly smaller than its complement. Measure areas in positive multiples of one fixed unit. -/

def passes (p : Person) (lenient : Prop) (s unit total : Nat) :=
  p=«rav-huna-b-r-yehoshua» ∧ 2*s<total ∧ (s<2*unit ∨ (lenient ∧ s=2*unit))

theorem gap (s u t : Nat) : (passes «rav-huna-b-r-yehoshua» True s u t ∧ ¬passes «rav-huna-b-r-yehoshua» False s u t) ↔ s=2*u ∧ 4*u<t := by
  unfold passes at *
  grind

theorem existsGap (u t : Nat) : (∃ s, passes «rav-huna-b-r-yehoshua» True s u t ∧ ¬passes «rav-huna-b-r-yehoshua» False s u t) ↔ 4*u<t := by
  simp only [gap]; simp

end Talmud.SownMinority
