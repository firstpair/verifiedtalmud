import VerifiedTalmud.Catalog

namespace Talmud.FestivalScrollExceptions
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:4:11.
MODELING: Compare the abolition report transmitted by Joshua ben Levi with Yohanan's Lod objection. Test Abba's answer limiting survival to Hanukkah and Purim. -/

def report (p : Person) (canceled : Prop) := p=«rabbi-yehoshua-b-levi» ∧ canceled

def incident (p : Person) (observed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ observed

def limited (canceled : Prop) (observed : Prop) (exceptional : Prop) := canceled → (observed ↔ exceptional)

def universal (canceled : Prop) (observed : Prop) := canceled → ¬observed

theorem whatLodRefutes (canceled : Prop) (observed : Prop) : report «rabbi-yehoshua-b-levi» canceled → incident «rabbi-yochanan-b-napacha» observed → ¬universal canceled observed := by
  unfold report incident universal at *
  grind

theorem reconciliationCondition (canceled : Prop) (observed : Prop) (exceptional : Prop) : report «rabbi-yehoshua-b-levi» canceled → incident «rabbi-yochanan-b-napacha» observed → (limited canceled observed exceptional ↔ exceptional) := by
  unfold report incident limited at *
  grind

end Talmud.FestivalScrollExceptions
