import VerifiedTalmud.Catalog

namespace Talmud.DepositDenial
open Catalog
set_option autoImplicit false

def fitness (p : Person) (l d f : Prop) := p=«rav-chisda» ∧ ((l ↔ ¬d) ∧ (f ↔ l))

theorem distinction (l d f : Prop) (h : fitness «rav-chisda» l d f) : (¬f ↔ d) ∧ ¬fitness «rav-chisda» l d (¬f) := by
  unfold fitness at *
  grind

theorem change (l d f : Prop) (x : fitness «rav-chisda» l d f) : fitness «rav-chisda» d l (¬f) ∧ ¬fitness «rav-chisda» d l f := by
  unfold fitness at *
  grind

end Talmud.DepositDenial
