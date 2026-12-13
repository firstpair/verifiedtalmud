import VerifiedTalmud.Catalog

namespace Talmud.LightAndPlacement
open Catalog

/- SOURCE: Chagigah 12a:8–12.
MODELING: Eleazar distinguishes the original light and the luminaries. The Rabbis instead separate creation from placement. Dates refer to the numbered creation days. -/

def special (p : Person) (installed : Nat) (firstLight : Nat) := p=«rabbi-elazar-b-pedat» ∧ firstLight=1 ∧ installed=4 ∧ firstLight<installed

def ordinary (made : Nat) (installed : Nat) := made=1 ∧ installed=4

theorem distinctChronologicalConclusions (made : Nat) (installed : Nat) : ordinary made installed → installed-made=3 ∧ made≠installed := by
  unfold ordinary at *
  grind

theorem insufficientTimingEvidence (installed : Nat) (firstLight : Nat) : special «rabbi-elazar-b-pedat» installed firstLight → ordinary 1 installed ∧ ¬ordinary 4 installed := by
  unfold special ordinary at *
  grind

end Talmud.LightAndPlacement
