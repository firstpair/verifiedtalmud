import VerifiedTalmud.Catalog

namespace Talmud.BarrelDelivery
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 4:2:6.
MODELING: Use the bracketed hundred barrels for ten denars. Distinguish the house versus vineyard test in Joshua ben Levi’s report from Yose’s later inference about using money. -/

def permitted (p : Person) (house : Prop) := p=«rabbi-yehoshua-b-levi» ∧ house

def balance (provided : Nat) (remaining : Nat) (used : Prop) := used ∧ provided+remaining=100

theorem independentQuestions (provided : Nat) (remaining : Nat) (house : Prop) (used : Prop) : permitted «rabbi-yehoshua-b-levi» house → balance provided remaining used → provided<100 → 0<remaining := by
  unfold permitted balance at *
  grind

theorem partialFulfillment (provided : Nat) (remaining : Nat) (extra : Nat) (house : Prop) (used : Prop) : permitted «rabbi-yehoshua-b-levi» house → balance provided remaining used → extra≤remaining → permitted «rabbi-yehoshua-b-levi» house ∧ balance (provided+extra) (remaining-extra) used := by
  unfold permitted balance at *
  grind

end Talmud.BarrelDelivery
