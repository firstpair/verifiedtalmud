import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 8:2:4. Rabbi Yohanan’s comparison turns on whether the cited rule extends to impure hands.
MODEL: Represent only the hand classes in the quoted dispute and their relationship to washing. A true flag means hands already pure. No identification of the schools with their founders.
-/
namespace Talmud.CupHandScope
open Catalog

def test (v : Person) (p : Prop) := v=«rabbi-meir» ∨ v=«rabbi-yose-b-chalafta» ∧ p

theorem criterion (p : Prop) :
    test «rabbi-meir» p ∧ ¬test «rabbi-yose-b-chalafta» p ↔ ¬p := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (p q : Prop) :
    (test «rabbi-meir» p ∧ test «rabbi-meir» q ∧ test «rabbi-yose-b-chalafta» p ∧ ¬test «rabbi-yose-b-chalafta» q) ↔ p ∧ ¬q := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.CupHandScope
