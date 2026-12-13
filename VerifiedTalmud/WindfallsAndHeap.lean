import VerifiedTalmud.Catalog

namespace Talmud.WindfallsAndHeap
open Catalog

/- SOURCE: Berakhot 40b:23–24.
MODELING: Use the analogy reported via Yohanan for a definite obligation triggered by collection into a heap. Restrict the test to the windfall example and distinguish uncertainty about previous tithing. -/

def exemption (abandoned : Prop) (due : Prop) := abandoned → ¬due

def trigger (p : Person) (piled : Prop) (certain : Prop) (due : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (piled ∧ certain → due)

theorem unrestrictedExemptionFails (abandoned : Prop) (piled : Prop) (certain : Prop) (due : Prop) : trigger «rabbi-yochanan-b-napacha» piled certain due → abandoned → piled → certain → ¬exemption abandoned due := by
  unfold exemption trigger at *
  grind

theorem limitsOfInference (abandoned : Prop) (piled : Prop) (certain : Prop) : abandoned → certain → ((∃ d : Prop, exemption abandoned d ∧ trigger «rabbi-yochanan-b-napacha» piled certain d) ↔ ¬piled) := by
  unfold exemption trigger
  intro ha hb
  constructor
  · grind
  · intro h
    exact ⟨False,by grind⟩

end Talmud.WindfallsAndHeap
