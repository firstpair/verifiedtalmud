import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 72a:6-8. Rabbi Yishmael and Rabbi Akiva assign different roles to the open-field verse and tradition.
MODEL: Compare support for the grave-cover conclusion under hypothetical removal of one source. No claim that an unavailable proof reverses the underlying law.
-/
namespace Talmud.TextOrTradition
open Catalog

def test (v : Person) (verse tradition : Prop) := (v=«rabbi-yishmael-b-elisha» ∧ tradition) ∨ (v=«rabbi-akiva» ∧ verse)

theorem agree (p t : Prop) :
    test «rabbi-yishmael-b-elisha» p t ∧ test «rabbi-akiva» p t ↔ p ∧ t := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem distinct (p t : Prop) :
    (test «rabbi-yishmael-b-elisha» p t ↔ test «rabbi-akiva» p t) ↔ (p ↔ t) := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.TextOrTradition
