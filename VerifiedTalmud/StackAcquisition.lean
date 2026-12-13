import VerifiedTalmud.Catalog

namespace Talmud.StackAcquisition
open Catalog
set_option autoImplicit false

def exchange (p : Person) (g s t : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((g ∨ s) ∧ t)

theorem repair (g s t : Prop) : (exchange «rabbi-eliezer-b-hyrcanus» g s t ∧ ¬ exchange «rabbi-eliezer-b-hyrcanus» g False t) ↔ ¬g ∧ s ∧ t := by
  unfold exchange at *
  grind

theorem notEnough (g s : Prop) : (¬ exchange «rabbi-eliezer-b-hyrcanus» g s False ∧ exchange «rabbi-eliezer-b-hyrcanus» g s True) ↔ g ∨ s := by
  unfold exchange at *
  grind

end Talmud.StackAcquisition
