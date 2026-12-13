import VerifiedTalmud.Catalog

namespace Talmud.SpiceBenchmark
open Catalog

/- SOURCE: Chullin 97b:8–9.
MODELING: Model Yohanan’s onion and leek benchmark and Abba’s proposed stronger comparison as symbolic detection cutoffs. Higher dilution is represented by larger numbers. -/

def concern (p : Person) (d onion pepper : Nat) := (p=«rabbi-yochanan-b-napacha» ∧ d≤onion) ∨ (p=«rabbi-abba» ∧ d≤pepper)

theorem gap (d a b : Nat) : concern «rabbi-abba» d a b ∧ ¬concern «rabbi-yochanan-b-napacha» d a b ↔ a<d ∧ d≤b := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-abba» := by decide
  unfold concern; grind

theorem exampleCase (a b : Nat) (h : 1000≤b) : (concern «rabbi-abba» 1000 a b ∧ ¬concern «rabbi-yochanan-b-napacha» 1000 a b) ↔ a<1000 := by
  rw [gap]; omega

end Talmud.SpiceBenchmark
