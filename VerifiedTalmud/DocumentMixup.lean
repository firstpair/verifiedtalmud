import VerifiedTalmud.Catalog

namespace Talmud.DocumentMixup
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 3:1:4.
MODELING: Eleazar bar Yose’s question distinguishes valid individual designation followed by confusion from missing designation. Model the stated repair for two intermingled bills. -/

def repair (p : Person) (first : Prop) (second : Prop) (mixed : Prop) := p=«rabbi-elazar-b-yose» ∧ mixed ∧ first ∧ second

theorem bothNeeded (first : Prop) (second : Prop) (mixed : Prop) : mixed → first → (¬repair «rabbi-elazar-b-yose» first second mixed ↔ ¬second) := by
  unfold repair at *
  grind

theorem symmetricRemedy (first : Prop) (second : Prop) (mixed : Prop) : repair «rabbi-elazar-b-yose» first second mixed ↔ repair «rabbi-elazar-b-yose» second first mixed := by
  unfold repair at *
  grind

end Talmud.DocumentMixup
