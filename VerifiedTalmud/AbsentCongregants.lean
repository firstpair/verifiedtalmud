import VerifiedTalmud.Catalog

namespace Talmud.AbsentCongregants
open Catalog
set_option autoImplicit false

def field (p : Person) (f c u : Prop) := p=«rabban-gamliel» ∧ (f ∧ (u → c))

theorem question (f c u : Prop) (h : field «rabban-gamliel» f c u) (n : ¬c) : ¬u ∧ ¬(f → c) := by
  unfold field at *
  grind

theorem limits (c : Prop) : (field «rabban-gamliel» True c False ∧ ¬field «rabban-gamliel» True c True) ↔ ¬c := by
  unfold field at *
  grind

end Talmud.AbsentCongregants
