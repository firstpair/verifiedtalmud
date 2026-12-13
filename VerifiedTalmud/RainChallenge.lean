import VerifiedTalmud.Catalog
/-! Taanit 24b:7–9. SOURCE: Shapur challenges the inference
from rain during the rainy season. MODEL: test only the strict
seasonal explanation, using the two narrated observations in Tammuz.
This is not a causal model of weather or prayer. -/
namespace Talmud.RainChallenge
open Catalog

def debate (king mother petitioner : Person) :=
  king=«king-shapur» ∧ mother=«ifera-hurmiz» ∧ petitioner=«rava»
def seasonal (season rain : Bool) := rain=true → season=true
def episode (king mother petitioner : Person) (season first later : Bool) :=
  debate king mother petitioner ∧ season=false ∧ first=false ∧ later=true

theorem underdetermined (r : Bool) : seasonal true r := by simp [seasonal]

theorem separates (s r : Bool) : ¬seasonal s r ↔ (s=false ∧ r=true) := by
  cases s <;> cases r <;> simp [seasonal]

theorem timing (s r u : Bool) (h : episode «king-shapur» «ifera-hurmiz» «rava» s r u) :
    seasonal s r ∧ ¬seasonal s u := by
  obtain ⟨_,rfl,rfl,rfl⟩ := h
  simp [seasonal]

theorem loss (s r u : Bool) (h : episode «king-shapur» «ifera-hurmiz» «rava» s r u)
    (forecast : Person → Bool → Bool) (early : forecast «rava» s=r) :
    forecast «rava» s ≠ u := by
  rw [early,h.2.2.1,h.2.2.2]
  decide

theorem possible : episode «king-shapur» «ifera-hurmiz» «rava» false false true ∧
    ¬seasonal false true := by simp [episode,debate,seasonal]

end Talmud.RainChallenge
