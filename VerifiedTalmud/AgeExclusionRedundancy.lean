import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 40b:12-13. Resh Lakish’s explicit age exclusion faces an objection that the contextual liability condition independently excludes minors.
MODEL: Model agreement on exclusion and test whether a contextual bar leaves any extra work for an age condition. Do not infer a universal spelling rule.
-/
namespace Talmud.AgeExclusionRedundancy
open Catalog

def test (v : Person) (a c : Prop) := v=«rabbi-shimon-b-lakish» ∧ (a ∧ c)

theorem criterion (a c : Prop) (q : c → a) :
    (test «rabbi-shimon-b-lakish» a c ↔ c) ∧ ¬test «rabbi-shimon-b-lakish» False c := by
  simp [test] at * <;> grind

theorem boundary (a c : Prop) :
    test «rabbi-shimon-b-lakish» True c ∧ ¬test «rabbi-shimon-b-lakish» a c ↔ c ∧ ¬a := by
  simp [test] at * <;> grind

end Talmud.AgeExclusionRedundancy
