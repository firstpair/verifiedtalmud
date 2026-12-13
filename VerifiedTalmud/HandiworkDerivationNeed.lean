import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 40b:4-6. Rav Huna’s report of Rav’s separate derivation for handiwork prompts a redundancy challenge to a broad reading of youth.
MODEL: Model the challenge by assuming a broad monetary rule would supply the result independently. Track the separate analogy, the proposed broad reading and the attempted extrapolation from a fine as alternative routes, not the ultimate damages ruling.
-/
namespace Talmud.HandiworkDerivationNeed
open Catalog

def test (v w : Person) (a b f : Prop) := v=«rav-huna» ∧ w=«rav» ∧ (a ∨ b ∨ f)

theorem criterion (a b f : Prop) :
    test «rav-huna» «rav» a b f ∧ ¬test «rav-huna» «rav» False b f ↔ a ∧ ¬b ∧ ¬f := by
  simp [test,«rav-huna»,«rav»] at * <;> grind

theorem boundary (a b f : Prop) (h : test «rav-huna» «rav» a b f) (q : ¬b) :
    (test «rav-huna» «rav» False b f ↔ f) ∧ (¬f → a) := by
  simp [test,«rav-huna»,«rav»] at * <;> grind

end Talmud.HandiworkDerivationNeed
