import VerifiedTalmud.Catalog

namespace Talmud.HoseaTest
open Catalog
set_option autoImplicit false

def proposal (p : Person) (h i : Prop) := p=«gomer-(daughter-of-diblaim)» ∧ (h → i)

theorem converse : proposal «gomer-(daughter-of-diblaim)» False True ∧ proposal «gomer-(daughter-of-diblaim)» False False := by
  unfold proposal at *
  grind

theorem cost (h i : Prop) (x : proposal «gomer-(daughter-of-diblaim)» h i) (y : ¬i) : ¬h ∧ ¬proposal «gomer-(daughter-of-diblaim)» True i := by
  unfold proposal at *
  grind

end Talmud.HoseaTest
