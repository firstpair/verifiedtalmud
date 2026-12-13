import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 43b:5-6. Rav explains the appeal of each person’s occupation and Rav Pappa compares persistence in one’s accustomed activity.
MODEL: Compare two workers with opposite occupations. Under the explicit stronger assumption of strict preference, let a and b mean each ranks the first occupation highest, even with the alternative available.
-/
namespace Talmud.OccupationPerspective
open Catalog

def test (v w : Person) (a b : Prop) := v=«rav» ∧ w=«rav-pappa» ∧ (a ∧ ¬b)

theorem criterion (a b : Prop) (h : test «rav» «rav-pappa» a b) :
    ¬(a ↔ b) ∧ ¬test «rav» «rav-pappa» b a := by
  simp [test,«rav»,«rav-pappa»] at * <;> grind

theorem boundary (a b c : Prop) (h : test «rav» «rav-pappa» a b) :
    ((a ↔ c) ↔ ¬(b ↔ c)) := by
  simp [test,«rav»,«rav-pappa»] at * <;> grind

end Talmud.OccupationPerspective
