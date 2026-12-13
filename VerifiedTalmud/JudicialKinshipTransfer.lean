import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 4:1:15. Rabbi Ishmael excludes kinship to either party, and the continuation transfers a restriction to witnesses.
MODEL: Track kinship of judges to the accused and injured party and of witnesses to the accused. The flag includes the additional witness test without ascribing the entire continuation to Ishmael.
-/
namespace Talmud.JudicialKinshipTransfer
open Catalog

def test (v : Person) (a b c t : Prop) := v=«rabbi-yishmael-b-elisha» ∧ (¬a ∧ ¬b ∧ (t → ¬c))

theorem criterion (a b c : Prop) :
    test «rabbi-yishmael-b-elisha» a b c False ∧ ¬test «rabbi-yishmael-b-elisha» a b c True ↔ ¬a ∧ ¬b ∧ c := by
  simp [test] at * <;> grind

theorem boundary (a b c : Prop) (h : ¬test «rabbi-yishmael-b-elisha» a b c True) :
    test «rabbi-yishmael-b-elisha» False b c True ↔ a ∧ ¬b ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.JudicialKinshipTransfer
