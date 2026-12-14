import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 41b:8-9. The comparison with Rabbi Meir’s fragments meets Rabbi Yohanan’s distinction about established worship.
MODEL: Model the objection through the two uncertainties about worship and revocation. A source known to have been worshipped needs established revocation rather than mere possibility.
-/
namespace Talmud.FragmentCertaintyAsymmetry
open Catalog

def test (v w : Person) (k r p : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-meir» ∧ (r ∨ (¬k ∧ p))

theorem criterion (r p : Prop) :
    test «rabbi-yochanan-b-napacha» «rabbi-meir» False r p ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-meir» True r p ↔ p ∧ ¬r := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-meir»] at * <;> grind

theorem boundary (k r : Prop) :
    (test «rabbi-yochanan-b-napacha» «rabbi-meir» k r True ↔ test «rabbi-yochanan-b-napacha» «rabbi-meir» k r False) ↔ k ∨ r := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-meir»] at * <;> grind

end Talmud.FragmentCertaintyAsymmetry
