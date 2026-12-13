import VerifiedTalmud.Catalog

namespace Talmud.PullingOrigin
open Catalog

/- SOURCE: Bava Metzia 47b:6–8.
MODELING: Compare Torah-level accounts of acquisition only. Ordinary produce sale, with payment and pulling considered separately before the later safeguard. -/

def pullingOrigin (p : Person) (paid : Prop) (pulled : Prop) :=
 (p=«rabbi-yochanan-b-napacha» ∧ (paid)) ∨ (p=«rabbi-shimon-b-lakish» ∧ (pulled))

theorem contrast (paid : Prop) (pulled : Prop) : pullingOrigin «rabbi-yochanan-b-napacha» paid pulled ∧ ¬pullingOrigin «rabbi-shimon-b-lakish» paid pulled ↔ paid ∧ ¬pulled := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold pullingOrigin; grind

theorem intersection (paid : Prop) (pulled : Prop) : (pullingOrigin «rabbi-yochanan-b-napacha» paid pulled ↔ pullingOrigin «rabbi-shimon-b-lakish» paid pulled) ↔ (paid ↔ pulled) := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold pullingOrigin; grind

end Talmud.PullingOrigin
