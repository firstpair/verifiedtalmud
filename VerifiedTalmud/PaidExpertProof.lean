import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 99b:15-16. Rabbi Yohanan’s contrasting statements are reconciled by paid versus unpaid service.
MODEL: Model the proposed route to exemption by established expertise and absence of pay. Failure of that evidentiary route alone is not an independent liability ruling.
-/
namespace Talmud.PaidExpertProof
open Catalog

def test (v : Person) (e p : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (e ∧ ¬p)

theorem criterion (e p : Prop) :
    test «rabbi-yochanan-b-napacha» True p ∧ ¬test «rabbi-yochanan-b-napacha» e p ↔ ¬e ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (e p : Prop) :
    ¬test «rabbi-yochanan-b-napacha» e p ∧ ¬test «rabbi-yochanan-b-napacha» True p ∧ ¬test «rabbi-yochanan-b-napacha» e False ↔ ¬e ∧ p := by
  simp [test] at * <;> grind

end Talmud.PaidExpertProof
