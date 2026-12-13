import VerifiedTalmud.Catalog

namespace Talmud.EarlierDryLand
open Catalog

/- SOURCE: Zevachim 113b:5.
MODELING: In the alternate exchange Yohanan reads dry land as a condition during the flood. Lakish invokes earlier dryness. Compare their grounds for explaining the phrase alone. -/

def earlierDryLand (p : Person) (earlier : Prop) (duringFlood : Prop) :=
 (p=«rabbi-yochanan-b-napacha» ∧ (duringFlood)) ∨ (p=«rabbi-shimon-b-lakish» ∧ (earlier))

theorem contrast (earlier : Prop) (duringFlood : Prop) : earlierDryLand «rabbi-shimon-b-lakish» earlier duringFlood ∧ ¬earlierDryLand «rabbi-yochanan-b-napacha» earlier duringFlood ↔ earlier ∧ ¬duringFlood := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold earlierDryLand; grind

theorem intersection (earlier : Prop) (duringFlood : Prop) : (earlierDryLand «rabbi-yochanan-b-napacha» earlier duringFlood ↔ earlierDryLand «rabbi-shimon-b-lakish» earlier duringFlood) ↔ (earlier ↔ duringFlood) := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold earlierDryLand; grind

end Talmud.EarlierDryLand
