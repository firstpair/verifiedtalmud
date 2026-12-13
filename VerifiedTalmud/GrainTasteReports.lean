import VerifiedTalmud.Catalog

namespace Talmud.GrainTasteReports
open Catalog

/- SOURCE: Jerusalem Talmud Challah 3:5:3.
MODELING: Compare the two reports attributed to Rabbi Yohanan before the remark about reversal. Treat majority as strict and hold taste fixed when testing quantities. -/

def flavor (p : Person) (tastes : Prop) := p=«rabbi-yochanan-b-napacha» ∧ tastes

def joint (p : Person) (grain : Nat) (other : Nat) (tastes : Prop) := p=«rabbi-yochanan-b-napacha» ∧ tastes ∧ other<grain

theorem difference (grain : Nat) (other : Nat) (tastes : Prop) : flavor «rabbi-yochanan-b-napacha» tastes ∧ ¬joint «rabbi-yochanan-b-napacha» grain other tastes ↔ tastes ∧ grain≤other := by
  unfold flavor joint at *
  grind

theorem recoveringAgreement (grain : Nat) (other : Nat) (extra : Nat) (tastes : Prop) : flavor «rabbi-yochanan-b-napacha» tastes → ¬joint «rabbi-yochanan-b-napacha» grain other tastes → (joint «rabbi-yochanan-b-napacha» (grain+extra) other tastes ↔ other-grain+1≤extra) := by
  unfold flavor joint at *
  grind

end Talmud.GrainTasteReports
