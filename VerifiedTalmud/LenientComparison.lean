import VerifiedTalmud.Catalog

namespace Talmud.LenientComparison
open Catalog
set_option autoImplicit false

def analogy (r l t : Prop) := ((r → l ∧ ¬t) ∧ (l → ¬t))

theorem strict (r l t : Prop) (x : analogy r l t) : (t → ¬r ∧ ¬l) ∧ (¬l → ¬r) := by
  unfold analogy at *
  grind

theorem limits (l t : Prop) : (analogy True l t ↔ l ∧ ¬t) ∧ (analogy False l t ↔ ¬(l ∧ t)) := by
  unfold analogy at *
  grind

end Talmud.LenientComparison
