import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 10:6:7. Rabbi Yose gives parallel positive and negative tests of disqualification.
MODEL: Restrict the correspondence to the cases at the opening of the chapter in the reported interpretation. Treat the effects on others and on oneself as separate decisions.
-/
namespace Talmud.DisqualificationParallel
open Catalog

def test (v : Person) (s o a : Prop) := v=«rabbi-yose-b-chalafta» ∧ ((s → ((o → a) ∧ (¬o → ¬a))))

theorem criterion (s o a : Prop) :
    (test «rabbi-yose-b-chalafta» s o a ∧ ¬test «rabbi-yose-b-chalafta» s o (¬a)) ↔ s ∧ (o ↔ a) := by
  simp [test] at * <;> grind

theorem boundary (s o a : Prop) (h : test «rabbi-yose-b-chalafta» s o a) :
    (test «rabbi-yose-b-chalafta» s (¬o) (¬a) ∧ (test «rabbi-yose-b-chalafta» s (¬o) a ↔ ¬s)) := by
  by_cases ho : o <;> by_cases ha : a <;> simp [test, ho, ha] at * <;> grind

end Talmud.DisqualificationParallel
