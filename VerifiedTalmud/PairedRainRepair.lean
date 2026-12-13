import VerifiedTalmud.Catalog

namespace Talmud.PairedRainRepair
open Catalog
set_option autoImplicit false

def repeatPrayer (p : Person) (r o : Prop) := p=«rav-zera» ∧ (¬r ∧ ¬o)

theorem repair (r o : Prop) : (repeatPrayer «rav-zera» r False ∧ ¬repeatPrayer «rav-zera» r o) ↔ ¬r ∧ o := by
  unfold repeatPrayer at *
  grind

theorem either (a b u v : Prop) : (repeatPrayer «rav-zera» a u ∨ repeatPrayer «rav-zera» b v) ↔ ¬((a ∨ u) ∧ (b ∨ v)) := by
  unfold repeatPrayer at *
  grind

end Talmud.PairedRainRepair
