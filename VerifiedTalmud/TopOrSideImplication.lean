import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 4:2:4. Rabbi Jonah reports the question whether a symbolic fence operates above or at the side.
MODEL: Treat top recognition as implying side recognition and compare it to the side-only reading. Do not resolve the later forked-pole explanation or identify the questioner by the divergent English name.
-/
namespace Talmud.TopOrSideImplication
open Catalog

def test (v : Person) (u t s : Prop) := v=«rabbi-yonah» ∧ (s ∧ (u ↔ t))

theorem criterion (t s : Prop) :
    (test «rabbi-yonah» True t s ∨ test «rabbi-yonah» False t s) ↔ s := by
  simp [test] at * <;> grind

theorem boundary (u t s : Prop) (h : test «rabbi-yonah» u t s) :
    test «rabbi-yonah» (¬u) (¬t) s ∧ ¬test «rabbi-yonah» (¬u) t s := by
  simp [test] at * <;> grind

end Talmud.TopOrSideImplication
