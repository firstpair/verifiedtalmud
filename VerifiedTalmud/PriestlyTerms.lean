import VerifiedTalmud.Catalog

namespace Talmud.PriestlyTerms
open Catalog
set_option autoImplicit false

def basis (p : Person) (d n : Prop) := p=«rava» ∧ (d ∧ ¬n)

theorem distinct (d n : Prop) (a g : Prop) (x : basis «rava» d n) (h : g → ¬ basis «rava» d n) (y : a → g) : ¬g ∧ ¬a := by
  unfold basis at *
  grind

theorem repair (d n : Prop) (x : basis «rava» d n) : ¬ basis «rava» d (¬n) ∧ ¬ basis «rava» (¬d) n ∧ ¬(d → n) := by
  unfold basis at *
  grind

end Talmud.PriestlyTerms
