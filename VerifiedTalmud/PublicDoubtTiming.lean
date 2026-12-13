import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 2:1:7. Rabbi Yohanan distinguishes prospective permission and retrospective purity for public-domain doubt.
MODEL: Use the proposed public versus private distinction in the first answer. Compare acceptance only in the considered doubtful cases, without resolving the later alternative.
-/
namespace Talmud.PublicDoubtTiming
open Catalog

def test (v : Person) (p a : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (p ∧ a)

theorem criterion (p a : Prop) :
    test «rabbi-yochanan-b-napacha» p True ∧ ¬test «rabbi-yochanan-b-napacha» p a ↔ p ∧ ¬a := by
  simp [test] at * <;> grind

theorem boundary (p a : Prop) :
    (test «rabbi-yochanan-b-napacha» p a ↔ test «rabbi-yochanan-b-napacha» (¬p) a) ↔ ¬a := by
  simp [test] at * <;> grind

end Talmud.PublicDoubtTiming
