import VerifiedTalmud.Catalog

namespace Talmud.FrequentHeave
open Catalog
set_option autoImplicit false

def analogy (p : Person) (f v e : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((f → e) ∧ (e → ¬v))

theorem gap (f v e : Prop) (x : analogy «rabbi-yose-b-chalafta» f v e) (q : v) : ¬f ∧ ¬e := by
  unfold analogy at *
  grind

theorem reason (f v : Prop) : (analogy «rabbi-yose-b-chalafta» f v True ∨ analogy «rabbi-yose-b-chalafta» f v False) ↔ ¬(f ∧ v) := by
  unfold analogy at *
  grind

end Talmud.FrequentHeave
