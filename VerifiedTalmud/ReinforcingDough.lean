import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 45a:13-16. The two reports of Shmuel qualify opposite clauses about dough in a kneading bowl.
MODEL: Read the later qualification as limiting nullification, following the Hebrew. Compare removal duties only.
-/
namespace Talmud.ReinforcingDough
open Catalog

def test (v : Person) (late bulk bond : Prop) := v=«shmuel-(amora)» ∧ ((late ∧ (bulk ∨ ¬bond)) ∨ (bulk ∧ ¬bond))

theorem difference (b r : Prop) :
    (test «shmuel-(amora)» True b r ∧ ¬test «shmuel-(amora)» False b r) ↔ (b ↔ r) := by
  simp [test] at * <;> grind

theorem stable (b r : Prop) :
    (∀ t, test «shmuel-(amora)» t b r) ↔ b ∧ ¬r := by
  constructor
  · intro h; exact (show b ∧ ¬r by simpa [test] using h False)
  · intro h t; exact ⟨rfl,Or.inr h⟩

end Talmud.ReinforcingDough
