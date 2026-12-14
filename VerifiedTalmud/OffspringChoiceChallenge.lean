import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 78a:15-17. Abaye tests Rabbi Yohanan’s reported choice of offerings against competing accounts of separate status.
MODEL: Test one selected offering. The joint designation analogy permits choosing the offspring only under independent status, with exactly one selected.
-/
namespace Talmud.OffspringChoiceChallenge
open Catalog

def test (v w : Person) (i m o : Prop) := v=«abaye» ∧ w=«rabbi-yochanan-b-napacha» ∧ ((m ↔ ¬o) ∧ (o → i))

theorem criterion (m o : Prop) :
    test «abaye» «rabbi-yochanan-b-napacha» True m o ∧ ¬test «abaye» «rabbi-yochanan-b-napacha» False m o ↔ ¬m ∧ o := by
  simp [test,«abaye»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (i m : Prop) :
    test «abaye» «rabbi-yochanan-b-napacha» i m False ∧ test «abaye» «rabbi-yochanan-b-napacha» i (¬m) True ↔ i ∧ m := by
  simp [test,«abaye»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.OffspringChoiceChallenge
