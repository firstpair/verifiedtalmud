import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 94b:13-14. Two surveys in the account of Hezekiah report no unlearned person in one area and no one ignorant of purity law in another.
MODEL: Track only the two negative search results, without extrapolation beyond those examined.
-/
namespace Talmud.HezekiahSurveyScope
open Catalog

def test (v : Person) (first second learned purity : Prop) := v=«hezekiah» ∧ (first → learned) ∧ (second → purity)

theorem criterion (a b : Prop) :
    (∀ l p, test «hezekiah» a b l p → l ∧ p) ↔ a ∧ b := by
  constructor
  · intro h
    exact h a b (by simp [test])
  · simp [test] <;> grind

theorem boundary (a b : Prop) :
    test «hezekiah» a b True False ∧ ¬test «hezekiah» a b False True ↔ a ∧ ¬b := by
  simp [test] at * <;> grind

end Talmud.HezekiahSurveyScope
