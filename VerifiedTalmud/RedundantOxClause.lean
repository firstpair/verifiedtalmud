import VerifiedTalmud.Catalog

namespace Talmud.RedundantOxClause
open Catalog

/- SOURCE: Eruvin 27b:11–12.
MODELING: Formalize Yohanan’s difficulty by granting that fleece suffices to infer hide and that the sheep clause independently covers fleece. Extra denotes a new use for the ox clause. -/

def inference (p : Person) (fleece : Prop) (hide : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (fleece → hide)

def needed (hide : Prop) (extra : Prop) := ¬hide ∨ extra

theorem onlyAdditionalUse (fleece : Prop) (hide : Prop) (extra : Prop) : inference «rabbi-yochanan-b-napacha» fleece hide → fleece → (needed hide extra ↔ extra) := by
  unfold inference needed at *
  grind

theorem priceOfNecessity (fleece : Prop) (hide : Prop) (extra : Prop) : needed hide extra → ¬extra → inference «rabbi-yochanan-b-napacha» fleece hide → ¬fleece := by
  unfold inference needed at *
  grind

end Talmud.RedundantOxClause
