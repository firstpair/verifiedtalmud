import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 7b:5-6. Rabbi Abbahu explains the elders by teaching. Shmuel’s example explains why a teaching may use ten for publicity.
MODEL: Compare the size of the gathering alone with a competing requirement of ten for blessing, not the substantive rule announced.
-/
namespace Talmud.TenForPublicity
open Catalog

def test (v : Person) (n : Nat) (publicity : Prop) := 10≤n ∧ (v=«shmuel-(amora)» ∨ (v=«rabbi-abahu» ∧ publicity))

theorem rival (n : Nat) (p : Prop) :
    test «shmuel-(amora)» n True ∧ test «rabbi-abahu» n p ↔ 10≤n ∧ p := by
  simp [test,«shmuel-(amora)»,«rabbi-abahu»] at * <;> grind

theorem insufficient (n : Nat) (h : 10≤n) :
    ¬(∀ p, ¬test «rabbi-abahu» n p) := by
  intro k; exact k True ⟨h,Or.inr ⟨rfl,trivial⟩⟩

end Talmud.TenForPublicity
