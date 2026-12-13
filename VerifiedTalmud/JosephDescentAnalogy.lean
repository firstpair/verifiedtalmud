import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 84a:9-11. Rabbi Yohanan answers the objection by invoking descent from Joseph, supported by two scriptural readings.
MODEL: Treat descent and the two warranting interpretations as premises of the reported reasoning. This formalizes neither a genealogical finding nor an empirical claim about the evil eye.
-/
namespace Talmud.JosephDescentAnalogy
open Catalog

def test (v w : Person) (d a b p : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«joseph» ∧ ((d ∧ (a ∨ b) → p))

theorem criterion (d a b : Prop) :
    ¬test «rabbi-yochanan-b-napacha» «joseph» d a b False ↔ d ∧ (a ∨ b) := by
  simp [test,«rabbi-yochanan-b-napacha»,«joseph»] at * <;> grind

theorem boundary (a b p : Prop) (h : test «rabbi-yochanan-b-napacha» «joseph» True a b p) (q : ¬p) :
    ¬a ∧ ¬b ∧ test «rabbi-yochanan-b-napacha» «joseph» False True True p := by
  simp [test,«rabbi-yochanan-b-napacha»,«joseph»] at * <;> grind

end Talmud.JosephDescentAnalogy
