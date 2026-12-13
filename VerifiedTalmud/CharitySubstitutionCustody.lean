import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 6a:15-16. Rav Nahman transmits Rav’s broad permission to replace a designated charity coin and the baraita marks receipt as a cutoff.
MODEL: Apply the baraita to the stated coin formulation. Track declaration, substitution and collection in chronological units. The loan must be capable of replacement and the deadline for giving is held fixed.
-/
namespace Talmud.CharitySubstitutionCustody
open Catalog

def test (v w : Person) (d s c : Nat) := v=«rav-nachman-b-yaakov» ∧ w=«rav» ∧ (d≤s ∧ s<c)

theorem criterion (d s c x : Nat) (h : test «rav-nachman-b-yaakov» «rav» d s c) :
    test «rav-nachman-b-yaakov» «rav» d (s+x) c ↔ x<c-s := by
  simp [test,«rav-nachman-b-yaakov»,«rav»] at * <;> grind

theorem boundary (d s c t : Nat) (h : test «rav-nachman-b-yaakov» «rav» d s c) :
    test «rav-nachman-b-yaakov» «rav» d s t ∧ ¬test «rav-nachman-b-yaakov» «rav» d t c ↔ c≤t := by
  simp [test,«rav-nachman-b-yaakov»,«rav»] at * <;> grind

end Talmud.CharitySubstitutionCustody
