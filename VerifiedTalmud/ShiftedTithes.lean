import VerifiedTalmud.Catalog

namespace Talmud.ShiftedTithes
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 9:6:2.
MODELING: Keep the two Meir statements distinct. Compare the opening unqualified rule to the final clause on alternatives, retaining the printed negative as a switch. Exclude the same-field same-kind case. -/

def agrees (p : Person) (differentField differentKind keepNeg : Prop) :=
 p=«rabbi-meir» ∧ ((differentField ∨ differentKind) → ¬keepNeg)

theorem reading (f k n : Prop) (h : f ∨ k) : agrees «rabbi-meir» f k n ↔ ¬n := by
  unfold agrees at *
  grind

theorem stable (f k : Prop) : (∀ n, agrees «rabbi-meir» f k n) ↔ ¬f ∧ ¬k := by
  unfold agrees at *
  constructor
  · intro h; have a := h True; grind
  · grind

end Talmud.ShiftedTithes
