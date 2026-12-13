import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 13a:5. Shmuel distinguishes familiar diners. The Gemara notes an additional change of practice in the proposed analogy.
MODEL: Compare possible extensions of the dining test to cases with a reminder. Leave the separate sleeping question open.
-/
namespace Talmud.FamiliarGuests
open Catalog

def test (v : Person) (known change allowChange : Prop) := v=«shmuel-(amora)» ∧ (¬known ∨ (change ∧ allowChange))

theorem identifiable (k c : Prop) :
    (test «shmuel-(amora)» k c True ↔ test «shmuel-(amora)» k c False) ↔ (k → ¬c) := by
  simp [test] at * <;> grind

theorem inverse (k c : Prop) (h : test «shmuel-(amora)» k c True) (n : ¬test «shmuel-(amora)» k c False) :
    k ∧ c := by
  simp [test] at * <;> grind

end Talmud.FamiliarGuests
