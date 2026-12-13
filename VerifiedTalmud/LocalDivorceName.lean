import VerifiedTalmud.Catalog

namespace Talmud.LocalDivorceName
open Catalog
set_option autoImplicit false

def adequate (p : Person) (localName otherName established : Prop) :=
  p = «rav-ashi» ∧ localName ∧ (established → otherName)

theorem two_places (a b : Prop) :
    adequate «rav-ashi» a b True ↔ adequate «rav-ashi» b a True := by
  unfold adequate
  grind

theorem detection (a b : Prop) :
    adequate «rav-ashi» a b False ∧ ¬adequate «rav-ashi» a b True ↔ a ∧ ¬b := by
  unfold adequate
  grind

end Talmud.LocalDivorceName
