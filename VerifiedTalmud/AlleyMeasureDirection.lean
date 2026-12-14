import VerifiedTalmud.Catalog

namespace Talmud.AlleyMeasureDirection
open Catalog

/- SOURCE: Eruvin 3b:6–10.
MODELING: Apply Nahman's reported five-handbreadth standard hypothetically to a lower bound and contrast six. Keep the two proposed resolutions distinct. -/

def small (p : Person) (cubits : Nat) (length : Nat) := p=«rav-nachman-b-yaakov» ∧ 5*cubits≤length

def large (cubits : Nat) (length : Nat) := 6*cubits≤length

theorem leniencyInterval (cubits : Nat) (length : Nat) : small «rav-nachman-b-yaakov» cubits length ∧ ¬large cubits length ↔ 5*cubits≤length ∧ length<6*cubits := by
  unfold small large at *
  grind

theorem twoSolutions (length : Nat) : small «rav-nachman-b-yaakov» 4 length → ¬large 4 length → 4≤length ∧ length<24 := by
  unfold small large at *
  grind

end Talmud.AlleyMeasureDirection
