import VerifiedTalmud.Catalog

namespace Talmud.BorderRoots
open Catalog

/- SOURCE: Jerusalem Talmud Orlah 1:1:20.
MODELING: Compare Zeira's qualification of the report from Yohanan with reading the latter without limitation. Use only two directions across the border. -/

def directed (p : Person) (outward : Prop) (count : Prop) := p=«rav-zera» ∧ (count ↔ outward)

def flat (p : Person) (count : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬count

theorem directionRecovered (outward : Prop) (count : Prop) : directed «rav-zera» outward count → (¬flat «rabbi-yochanan-b-napacha» count ↔ outward) := by
  unfold directed flat at *
  grind

theorem reversalTest (outward : Prop) (count : Prop) : directed «rav-zera» outward count → ∀ c : Prop, directed «rav-zera» (¬outward) c → ¬(flat «rabbi-yochanan-b-napacha» count ∧ flat «rabbi-yochanan-b-napacha» c) := by
  unfold directed flat at *
  grind

end Talmud.BorderRoots
