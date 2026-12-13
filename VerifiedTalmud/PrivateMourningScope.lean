import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 24a:16. Rav Yosef answers the Sabbath objection by citing Rabbi Yohanan on private mourning.
MODEL: Treat a rite in the cited setting as observed in private but suspended in public. Let p denote private and b observance. Let g test the objection’s unrestricted suspension premise.
-/
namespace Talmud.PrivateMourningScope
open Catalog

def test (v w : Person) (p b g : Prop) := v=«rav-yosef-b-chiyya» ∧ w=«rabbi-yochanan-b-napacha» ∧ ((p ↔ b) ∧ (g → ¬b))

theorem criterion (p b : Prop) (q : test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» p b False) :
    test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» p b True ↔ ¬p := by
  simp [test,«rav-yosef-b-chiyya»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (p g q : Prop) (h : test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» p True g) (k : test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» q False g) :
    ¬g ∧ p ∧ ¬q := by
  simp [test,«rav-yosef-b-chiyya»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.PrivateMourningScope
