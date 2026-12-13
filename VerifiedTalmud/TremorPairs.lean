import VerifiedTalmud.Catalog

namespace Talmud.TremorPairs
open Catalog
set_option autoImplicit false

def prediction (p : Person) (t d : Prop) := p=«rav-ketina» ∧ (t → d)

theorem rebuttal (t : Prop) (x : prediction «rav-ketina» t False) : ¬t ∧ ¬ prediction «rav-ketina» True False := by
  unfold prediction at *
  grind

theorem limit : prediction «rav-ketina» True True ∧ prediction «rav-ketina» False True := by
  unfold prediction at *
  grind

end Talmud.TremorPairs
