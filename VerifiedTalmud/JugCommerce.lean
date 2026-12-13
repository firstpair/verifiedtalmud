import VerifiedTalmud.Catalog

namespace Talmud.JugCommerce
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 1:2:1–2.
MODELING: Combine the sealed-jug condition with Zeira’s distinction between private and professional sellers. Compare Mana’s suggested extension to professional buyers, without equating a necessary condition with the whole law of tithe purchases. -/

def bundled (p : Person) (sealed usual sellerPro : Prop) :=
  p = «rav-zera» ∧ sealed ∧ usual ∧ ¬sellerPro
def extended (s u a b : Prop) := bundled «rav-zera» s u a ∧ ¬b

theorem buyer (s u a b : Prop) :
    (bundled «rav-zera» s u a ∧ ¬extended s u a b) ↔ s ∧ u ∧ ¬a ∧ b := by
  unfold extended bundled
  grind

theorem symmetry (s u a b : Prop) :
    extended s u a b ↔ extended s u b a := by
  unfold extended bundled
  grind

theorem sellerOnly (s u a b : Prop) :
    (bundled «rav-zera» s u a ∧ ¬bundled «rav-zera» s u b) ↔ s ∧ u ∧ ¬a ∧ b := by
  unfold bundled
  grind

end Talmud.JugCommerce
