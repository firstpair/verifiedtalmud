import VerifiedTalmud.Catalog

namespace Talmud.ShezuriMandate
open Catalog
set_option autoImplicit false

def later (chain ship caravan : Prop) := chain ∨ ship ∨ caravan
def expanded (p : Person) (chain ship caravan sick : Prop) :=
  later chain ship caravan ∨ (p = «rabbi-shimon-shezuri» ∧ sick)

theorem novel (c s t d : Prop) :
    (expanded «rabbi-shimon-shezuri» c s t d ∧ ¬later c s t) ↔
    d ∧ ¬c ∧ ¬s ∧ ¬t := by
  unfold expanded later
  grind

theorem allStages (c s t d : Prop) :
    ((c ↔ later c s t) ∧ (later c s t ↔ expanded «rabbi-shimon-shezuri» c s t d)) ↔
    ((s ∨ t ∨ d) → c) := by
  unfold expanded later
  grind

end Talmud.ShezuriMandate
