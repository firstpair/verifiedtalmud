import VerifiedTalmud.Catalog

namespace Talmud.BreachBeforeShabbat
open Catalog
set_option autoImplicit false

def argument (p : Person) (b o l : Prop) := p=«abaye» ∧ ((¬b → o) ∧ (o → l))

theorem forced (b o l : Prop) (x : argument «abaye» b o l) (h : ¬l) : b ∧ ¬o := by
  unfold argument at *
  grind

theorem cannotReverse : argument «abaye» True False True ∧ argument «abaye» True False False := by
  unfold argument at *
  grind

end Talmud.BreachBeforeShabbat
