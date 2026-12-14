import VerifiedTalmud.Catalog

namespace Talmud.AdditionalExemption
open Catalog

/- SOURCE: Jerusalem Talmud Chagigah 1:1:10.
MODELING: Test the argument from the word also in the report about Yehuda. Included refers to the pilgrimage requirement only. -/

def reading (p : Person) (also : Prop) (agrees : Prop) (included : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (also → agrees) ∧ (agrees → ¬included)

theorem consequence (also : Prop) (agrees : Prop) (included : Prop) : reading «rabbi-yehudah-b-ilai» also agrees included → also → ¬included := by
  unfold reading at *
  grind

theorem limitOfUsage (also : Prop) : ¬also → ∀ b : Prop, reading «rabbi-yehudah-b-ilai» also False b := by
  unfold reading at *
  grind

end Talmud.AdditionalExemption
