import VerifiedTalmud.Catalog

namespace Talmud.TempleReadingSupport
open Catalog

/- SOURCE: Berakhot 62b:16–17.
MODELING: Rabbi Yohanan gives the Temple interpretation. Count the two further speakers as split between that reading and the atonement money, leaving their order open. Include the two determinate initial readings. -/

def splitRule (p : Person) (firstTemple : Nat) (secondTemple : Nat) (temple : Nat) (money : Nat) := p=«rabbi-yochanan-b-napacha» ∧ firstTemple+secondTemple=1 ∧ temple=1+firstTemple+secondTemple ∧ money+firstTemple+secondTemple=3

theorem noNumericalPreference (firstTemple : Nat) (secondTemple : Nat) (temple : Nat) (money : Nat) : splitRule «rabbi-yochanan-b-napacha» firstTemple secondTemple temple money → temple=money ∧ temple=2 := by
  unfold splitRule at *
  grind

theorem assignmentAmbiguity (firstTemple : Nat) (secondTemple : Nat) (temple : Nat) (money : Nat) : splitRule «rabbi-yochanan-b-napacha» firstTemple secondTemple temple money → (firstTemple=1 ↔ secondTemple=0) := by
  unfold splitRule at *
  grind

end Talmud.TempleReadingSupport
