import VerifiedTalmud.Catalog

namespace Talmud.AuthorizedComparison
open Catalog
set_option autoImplicit false

def analogy (a c : Prop) := (a ∧ ¬c)

theorem counter (a c : Prop) (h : analogy a c) : ¬(a → c) ∧ ¬(¬c → ¬a) := by
  unfold analogy at *
  grind

theorem hinge (a c : Prop) (h : ¬c) : (¬analogy a c ↔ ¬a) ∧ (¬a → (a → c)) := by
  unfold analogy at *
  grind

end Talmud.AuthorizedComparison
