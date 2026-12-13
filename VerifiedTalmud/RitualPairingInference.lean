import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 72b:12-14. Rav Yosef invokes Rabbi Akiva’s inclusion, and the discussion questions an inference from paired exemptions.
MODEL: Assume impurity already exempts from appearance. Compare extension to the uncircumcised with an independent unfitness explanation for that exemption. Pairing in this case need not support a shared status universally.
-/
namespace Talmud.RitualPairingInference
open Catalog

def test (v w : Person) (e i r : Prop) := v=«rav-yosef-b-chiyya» ∧ w=«rabbi-akiva» ∧ (r ↔ e ∨ i)

theorem criterion (e i : Prop) :
    test «rav-yosef-b-chiyya» «rabbi-akiva» e i True ∧ test «rav-yosef-b-chiyya» «rabbi-akiva» (¬e) i True ↔ i := by
  simp [test,«rav-yosef-b-chiyya»,«rabbi-akiva»] at * <;> grind

theorem boundary (e i r : Prop) (h : test «rav-yosef-b-chiyya» «rabbi-akiva» e i r) (q : ¬i) :
    (r ↔ e) ∧ ¬test «rav-yosef-b-chiyya» «rabbi-akiva» (¬e) i r := by
  simp [test,«rav-yosef-b-chiyya»,«rabbi-akiva»] at * <;> grind

end Talmud.RitualPairingInference
