import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 14a:4. The account reconciles Rabbi Akiva’s ordination of Rabbi Meir with the later accepted ordination by Rabbi Yehuda ben Bava.
MODEL: Track whether each ordination occurred and whether its recipient was accepted at that stage. Test whether acceptance can identify the only ordaining authority.
-/
namespace Talmud.MeirOrdinationHistory
open Catalog

def test (v : Person) (o a : Prop) := o ∧ (v=«rabbi-akiva» ∧ ¬a ∨ v=«rabbi-yehudah-b-bava» ∧ a)

theorem criterion (o a : Prop) :
    test «rabbi-akiva» o a ∨ test «rabbi-yehudah-b-bava» o a ↔ o := by
  simp [test,«rabbi-akiva»,«rabbi-yehudah-b-bava»] at * <;> grind

theorem boundary (o a i j : Prop) (h : test «rabbi-akiva» o a) (q : test «rabbi-yehudah-b-bava» i j) :
    (o ↔ i) ∧ ¬(a ↔ j) ∧ ¬(o → a) := by
  simp [test,«rabbi-akiva»,«rabbi-yehudah-b-bava»] at * <;> grind

end Talmud.MeirOrdinationHistory
