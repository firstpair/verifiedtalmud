import VerifiedTalmud.Catalog

namespace Talmud.InformalRefusalInterpretation
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 13:1:13.
MODELING: Compare only the two reported forms. Assume the same circumstances as in the anecdotes, and no claim of necessity for either form. -/

def cases (indirect : Prop) (recognized : Prop) := (indirect → recognized)

def explicitCase (p : Person) (direct : Prop) (recognized : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (direct → recognized)

theorem failureOfFormalism (indirect : Prop) (direct : Prop) (recognized : Prop) : indirect → ¬direct → cases indirect recognized → ¬(recognized → direct) := by
  unfold cases at *
  grind

theorem broadening (indirect : Prop) (direct : Prop) (recognized : Prop) : cases indirect recognized → explicitCase «rabbi-yehudah-b-ilai» direct recognized → (¬recognized → ¬indirect ∧ ¬direct) ∧ cases False False ∧ explicitCase «rabbi-yehudah-b-ilai» False False := by
  unfold cases explicitCase at *
  grind

end Talmud.InformalRefusalInterpretation
