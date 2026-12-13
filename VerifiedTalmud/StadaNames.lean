import VerifiedTalmud.Catalog

namespace Talmud.StadaNames
open Catalog
set_option autoImplicit false

def husbandReading (speaker child husband : Person) (namedStada : Person → Prop) :=
  speaker = «rav-chisda» ∧ child = «ben-stada» ∧ namedStada husband

theorem challenge (n : Person → Prop) (different : ¬n «pappos-b-yehuda»)
    (h : Person) (r : husbandReading «rav-chisda» «ben-stada» h n) :
    h ≠ «pappos-b-yehuda» := by
  intro eq
  exact different (eq ▸ r.2.2)

theorem alternative (n : Person → Prop) (different : ¬n «pappos-b-yehuda»)
    (maternal nickname : Prop) :
    (husbandReading «rav-chisda» «ben-stada» «pappos-b-yehuda» n ∨ maternal ∨ nickname)
    ∧ ¬maternal ↔ nickname ∧ ¬maternal := by
  unfold husbandReading
  grind

end Talmud.StadaNames
