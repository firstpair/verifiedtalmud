import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 75b:8-9. Rabbi Yishmael and Rabbi Akiva pair different conversion and priesthood accounts. A separate explanation is given for the restriction under Rabbi Akiva.
MODEL: Test compatibility with these two reports alone.
-/
namespace Talmud.SamaritanAccounts
open Catalog

def test (v : Person) (conversion priests : Prop) := (conversion ↔ v=«rabbi-akiva») ∧ (priests ↔ v=«rabbi-akiva»)

theorem mixed (c p : Prop) :
    ¬(test «rabbi-yishmael-b-elisha» c p ∨ test «rabbi-akiva» c p) ↔ ¬(c ↔ p) := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem exchange (c p : Prop) :
    test «rabbi-yishmael-b-elisha» c p ↔ test «rabbi-akiva» (¬c) (¬p) := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.SamaritanAccounts
