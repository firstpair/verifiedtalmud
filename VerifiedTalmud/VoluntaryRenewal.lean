import VerifiedTalmud.Catalog

namespace Talmud.VoluntaryRenewal
open Catalog
set_option autoImplicit false

def renew (p : Person) (c a l : Prop) := p=«rava» ∧ ((l ↔ c ∧ ¬a))

theorem settle (c a l : Prop) (x : renew «rava» c a l) (h : c) : (l ↔ ¬a) ∧ ¬(a ∧ l) := by
  unfold renew at *
  grind

theorem history (c a : Prop) : (renew «rava» c a False ∧ ¬renew «rava» c False False) ↔ c ∧ a := by
  unfold renew at *
  grind

end Talmud.VoluntaryRenewal
