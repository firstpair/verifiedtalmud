import VerifiedTalmud.Catalog

namespace Talmud.InterruptedPrayer
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 4:4:4.
MODELING: Model Rav’s instruction to stop upon remembering prior prayer separately from the restrictive transmission about initiating prayer in doubt. Other reports of Yohanan are left open. -/

def stop (p : Person) (underway : Prop) (remembered : Prop) := p=rav ∧ underway ∧ remembered

def withhold (p : Person) (underway : Prop) (uncertain : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬underway ∧ uncertain

theorem distinctDecisions (underway : Prop) (remembered : Prop) (uncertain : Prop) : stop rav underway remembered → ¬withhold «rabbi-yochanan-b-napacha» underway uncertain := by
  unfold stop withhold at *
  grind

theorem neitherInstruction (underway : Prop) (remembered : Prop) (uncertain : Prop) : ¬stop rav underway remembered ∧ ¬withhold «rabbi-yochanan-b-napacha» underway uncertain ↔ (underway → ¬remembered) ∧ (¬underway → ¬uncertain) := by
  unfold stop withhold at *
  grind

end Talmud.InterruptedPrayer
