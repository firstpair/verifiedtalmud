import VerifiedTalmud.Catalog

namespace Talmud.DanielAllusion
open Catalog

/- SOURCE: Yoma 76b:8–11.
MODELING: Compare the water-as-external analogy and Ashi’s direct reading of Daniel. Record available arguments, not independent rulings or the strength of an allusion. -/

def supported (p : Person) (anoint external doubled : Prop) := p=«rav-ashi» ∧ anoint ∧ (external ∨ doubled)

theorem gap (a e : Prop) : supported «rav-ashi» a e True ∧ ¬supported «rav-ashi» a e False ↔ a ∧ ¬e := by
  unfold supported at *
  grind

theorem stable (a d : Prop) : supported «rav-ashi» a True d ∧ supported «rav-ashi» a False d ↔ a ∧ d := by
  unfold supported at *
  grind

end Talmud.DanielAllusion
