import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 29b:5. Rav Ashi excludes redemption and indirect value from the explanation of the dispute.
MODEL: Contrast present permitted benefit with hypothetical redemption and future monetary consequences.
-/
namespace Talmud.PresentBenefit
open Catalog

def test (v : Person) (benefit redemption later : Prop) := benefit ∨ (v≠«rav-ashi» ∧ (redemption ∨ later))

theorem ignored (b r l : Prop) :
    (b ∨ r ∨ l) ∧ ¬test «rav-ashi» b r l ↔ ¬b ∧ (r ∨ l) := by
  simp [test] at * <;> grind

theorem isolate (b c r l : Prop) :
    (test «rav-ashi» b r l ↔ test «rav-ashi» c l r) ↔ (b ↔ c) := by
  simp [test] at * <;> grind

end Talmud.PresentBenefit
