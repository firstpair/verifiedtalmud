import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 3:1:2. Rabbi Zeira confines the inclusion to the monetary provision.
MODEL: Compare the limited reading with a hypothetical extension to marriage too. Flags mark independent eligibility and inclusion for payment. Test the scope of the derivation only.
-/
namespace Talmud.MonetaryExpansionLimit
open Catalog

def test (v : Person) (b i e : Prop) := v=«rav-zera» ∧ (i ∧ (b ∨ e))

theorem criterion (i e : Prop) :
    test «rav-zera» True i e ∧ ¬test «rav-zera» False i e ↔ i ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (b i : Prop) :
    test «rav-zera» b i True ∧ ¬test «rav-zera» b i False ↔ ¬b ∧ i := by
  simp [test] at * <;> grind

end Talmud.MonetaryExpansionLimit
