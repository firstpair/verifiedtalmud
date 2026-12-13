import VerifiedTalmud.Catalog
/-! 88b:3–6. Model Yose’s account of resort to a count only after the chain of reports yields no answer. Assume a full final court of seventy-one with two possible votes. -/
namespace Talmud.YoseCourt
open Catalog

def majority (source : Person) (heard : Bool) (yes no : Nat) :=
  source = «rabbi-yose-b-chalafta» ∧ heard = false ∧ yes + no = 71 ∧ no < yes

theorem threshold (b : Bool) (y n : Nat) (h : y + n = 71) :
    majority «rabbi-yose-b-chalafta» b y n ↔ b = false ∧ 36 ≤ y := by
  simp [majority,h]
  omega

theorem decisive (y n : Nat) (h : y+n = 71) :
    majority «rabbi-yose-b-chalafta» false y n ↔ ¬ majority «rabbi-yose-b-chalafta» false n y := by
  simp [majority]
  omega

theorem earlierAnswer (y n : Nat) : ¬ majority «rabbi-yose-b-chalafta» true y n ∧ ¬ majority «rabbi-yose-b-chalafta» true n y := by
  simp [majority]

end Talmud.YoseCourt
