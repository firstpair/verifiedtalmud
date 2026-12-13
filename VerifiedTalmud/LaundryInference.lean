import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 20b:5. Rav Hisda appeals to professional practice. Section 6 challenges the proof with occupational absorption.
MODEL: On Pappa’s known-owner case, compare two possible exceptions to a restriction.
-/
namespace Talmud.LaundryInference
open Catalog

def exception (v : Person) (newCloth busy : Prop) :=
  (v=«rav-chisda» ∧ newCloth) ∨ busy

theorem diagnostic (n b : Prop) :
    (exception «rav-chisda» n b ∧ ¬b) ↔ n ∧ ¬b := by
  simp [exception]; grind

theorem noProof (n : Prop) :
    exception «rav-chisda» n True ∧ exception «rav-chisda» (¬n) True := by
  simp [exception]

def restricted (v : Person) (known old busy : Prop) :=
  (v=«rav-pappa» → known) ∧ (v=«rav-chisda» → known ∧ old) ∧ ¬busy

theorem separates (k o b : Prop) :
    (restricted «rav-pappa» k o b ∧ ¬restricted «rav-chisda» k o b) ↔
    k ∧ ¬o ∧ ¬b := by
  simp [restricted,«rav-pappa»,«rav-chisda»]; grind

end Talmud.LaundryInference
