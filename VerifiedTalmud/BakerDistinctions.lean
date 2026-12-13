import VerifiedTalmud.Catalog
/-! 4:10:2. Model the two proposed explanations before deciding between them. Ordinary versus teruma and dry versus moistened are distinct axes. -/
namespace Talmud.BakerDistinctions
open Catalog

def prohibits (p : Person) (teruma : Bool) := p = «rabbi-ila-jerusalem» ∧ teruma = true
def colleagues (wet : Bool) := wet = true
theorem disagreement (t w : Bool) :
    ¬ (prohibits «rabbi-ila-jerusalem» t ↔ colleagues w) ↔ t ≠ w := by
  cases t <;> cases w <;> simp [prohibits,colleagues]
theorem examples : (prohibits «rabbi-ila-jerusalem» true ∧ ¬ colleagues false) ∧
    (colleagues true ∧ ¬ prohibits «rabbi-ila-jerusalem» false) := by simp [prohibits,colleagues]

end Talmud.BakerDistinctions
