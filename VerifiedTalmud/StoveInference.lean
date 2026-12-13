import VerifiedTalmud.Catalog

namespace Talmud.StoveInference
open Catalog
set_option autoImplicit false

def list (p : Person) (c l t : Prop) := p=«rav-safra» ∧ ((c → l ∧ t) ∧ t)

theorem decline (c l t : Prop) (x : list «rav-safra» c l t) (q : ¬c) : t ∧ ¬(t → c) ∧ list «rav-safra» c (¬l) t := by
  unfold list at *
  grind

theorem room (c t : Prop) : (list «rav-safra» c True t ∧ list «rav-safra» c False t) ↔ ¬c ∧ t := by
  unfold list at *
  grind

end Talmud.StoveInference
