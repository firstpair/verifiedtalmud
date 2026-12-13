import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 11b:12. Rabbi Yehuda transfers the bundle requirement by verbal analogy while the Sages reject that derivation.
MODEL: Hold ordinary eligibility fixed as a separate prerequisite. Track the transfer only, not other reasons to bind.
-/
namespace Talmud.HyssopAnalogy
open Catalog

def test (v : Person) (e b a : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (e ∧ (a → b))

theorem criterion (e b : Prop) :
    test «rabbi-yehudah-b-ilai» e b False ∧ ¬test «rabbi-yehudah-b-ilai» e b True ↔ e ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (e b a : Prop) (h : test «rabbi-yehudah-b-ilai» e b a) :
    test «rabbi-yehudah-b-ilai» e True a ∧ (test «rabbi-yehudah-b-ilai» e False a ↔ ¬a) := by
  simp [test] at * <;> grind

end Talmud.HyssopAnalogy
