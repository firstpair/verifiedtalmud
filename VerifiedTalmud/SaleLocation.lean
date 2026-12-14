import VerifiedTalmud.Catalog

namespace Talmud.SaleLocation
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 7:5:1.
MODELING: Restrict to an entire sale with no partnership interest and compare the four combinations of locations. Test the enhanced restitution condition alone. -/

def enhanced (takingOutside : Prop) (saleOutside : Prop) := takingOutside ∨ saleOutside

theorem noAsymmetricException (takingOutside : Prop) (saleOutside : Prop) : enhanced takingOutside saleOutside ↔ enhanced saleOutside takingOutside := by
  unfold enhanced at *
  grind

theorem whenLocationMatters (takingOutside : Prop) : ¬(enhanced takingOutside True ↔ enhanced takingOutside False) ↔ ¬takingOutside := by
  unfold enhanced at *
  grind

end Talmud.SaleLocation
