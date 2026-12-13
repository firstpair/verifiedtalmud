import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 4:1:9. Rav allows Neilah to discharge evening prayer. Jonah objects to seven instead of eighteen. Yose distinguishes the unresolved havdalah concern.
MODEL: Test two independent objections, count mismatch and missing havdalah. Treat leniency as answering the count question alone.
-/
namespace Talmud.NeilahSubstitutionQuestions
open Catalog

def test (v : Person) (critic : Person) (lenient havdalah : Prop) (closing : Nat) := v=«rav» ∧ critic=«rabbi-yonah» ∧ (lenient ∨ closing≥18) ∧ havdalah

theorem criterion (h : Prop) (c : Nat) :
    test «rav» «rabbi-yonah» True h c ∧ ¬test «rav» «rabbi-yonah» False h c ↔ h ∧ c<18 := by
  simp [test,«rav»,«rabbi-yonah»] at * <;> grind

theorem boundary (l : Prop) (n : Nat) :
    test «rav» «rabbi-yonah» l True (7+n) ∧ ¬test «rav» «rabbi-yonah» l False (7+n) ↔ l ∨ 11≤n := by
  simp [test,«rav»,«rabbi-yonah»] at * <;> grind

end Talmud.NeilahSubstitutionQuestions
