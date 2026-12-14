import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 41b:8-10. A direct report of Rabbi’s position on a partial deed contradicts Rav Yosef’s proposed restriction to payment.
MODEL: Encode his proposed account by requiring a payment dispute and denying a deed dispute. Compare the baraita’s explicit deed disagreement with silence on payment.
-/
namespace Talmud.PartialDeedRefutation
open Catalog

def test (v w : Person) (p d : Prop) := v=«rav-yosef-b-chiyya» ∧ w=«rabi» ∧ (p ∧ ¬d)

theorem criterion (p : Prop) :
    ¬test «rav-yosef-b-chiyya» «rabi» p True ∧ (test «rav-yosef-b-chiyya» «rabi» p False ↔ p) := by
  simp [test,«rav-yosef-b-chiyya»,«rabi»] at * <;> grind

theorem boundary (p d : Prop) :
    ¬test «rav-yosef-b-chiyya» «rabi» p d ∧ test «rav-yosef-b-chiyya» «rabi» (¬p) d ↔ ¬p ∧ ¬d := by
  simp [test,«rav-yosef-b-chiyya»,«rabi»] at * <;> grind

end Talmud.PartialDeedRefutation
