import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 4b:9-12. Rabbi Yose distinguishes a duty to designate from holiness dependent on designation.
MODEL: Compare effective designation with the counterfactual absence of designation. Use dependence as the criterion in his proposed reply, leaving Rabbi Jacob’s identity unassigned.
-/
namespace Talmud.FirstbornDesignationCause
open Catalog

def test (v : Person) (a b : Prop) := v=«rabbi-yose-b-chalafta» ∧ (a ∧ ¬b)

theorem criterion (a : Prop) :
    test «rabbi-yose-b-chalafta» a False ∧ ¬test «rabbi-yose-b-chalafta» a True ↔ a := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) (h : b → a) :
    ¬test «rabbi-yose-b-chalafta» a b ↔ (a ↔ b) := by
  simp [test] at * <;> grind

end Talmud.FirstbornDesignationCause
