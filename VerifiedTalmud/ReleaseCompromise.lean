import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 42b:11-12. The mediating view follows Rabbi Tarfon for the two explicit cases and Rabbi Akiva otherwise.
MODEL: Test the need for a document alone, conditional on emancipation. The flag marks an explicit case.
-/
namespace Talmud.ReleaseCompromise
open Catalog

def test (v : Person) (required : Prop) := (required ↔ v=«rabbi-akiva»)

theorem first (e : Prop) :
    test «rabbi-tarfon» (¬e) ↔ e := by
  simp [test,«rabbi-tarfon»,«rabbi-akiva»] at * <;> grind

theorem partition (e : Prop) :
    (test «rabbi-tarfon» (¬e) ∨ test «rabbi-akiva» (¬e)) ∧ ¬(test «rabbi-tarfon» (¬e) ∧ test «rabbi-akiva» (¬e)) := by
  simp [test,«rabbi-tarfon»,«rabbi-akiva»] at * <;> grind

end Talmud.ReleaseCompromise
