import VerifiedTalmud.Catalog

namespace Talmud.RepeatedBenedictions
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 1:1:13.
MODELING: Jeremiah’s proposed inference from seven days of blessings. Yose’s mourning parallel challenges a uniform inference from recurring mention to repeating the act itself. -/

def proposal (p : Person) (blessings : Prop) (repetition : Prop) := p=«rabbi-yirmeyah» ∧ (blessings → repetition)

def counter (blessings : Prop) (repetition : Prop) := blessings ∧ ¬repetition

theorem mourningObjection (blessings : Prop) (repetition : Prop) : counter blessings repetition → ¬proposal «rabbi-yirmeyah» blessings repetition := by
  unfold proposal counter at *
  grind

theorem limitOfAnalogy (blessings : Prop) (repetition : Prop) (parallel : Prop) : counter blessings repetition → ((parallel → proposal «rabbi-yirmeyah» blessings repetition) ↔ ¬parallel) := by
  unfold proposal counter at *
  grind

end Talmud.RepeatedBenedictions
