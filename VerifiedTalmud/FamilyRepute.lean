import VerifiedTalmud.Catalog

namespace Talmud.FamilyRepute
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 9:7:1–2.
MODELING: Yohanan’s opening concerns the effect of a vow on the child’s reputation. Presume the petitioner would not have vowed on knowing the relevant consequence. Contrast a personal-honor-only test. -/

def opening (p : Person) (self : Prop) (child : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (self ∨ child)

theorem criterion (self : Prop) (child : Prop) : opening «rabbi-yochanan-b-napacha» self child ∧ ¬self ↔ child ∧ ¬self := by
  unfold opening at *
  grind

theorem consequence (self : Prop) (child : Prop) : ¬opening «rabbi-yochanan-b-napacha» self child ↔ ¬child ∧ ¬self := by
  unfold opening at *
  grind

end Talmud.FamilyRepute
