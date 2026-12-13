import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 22b:2. Rabbi Natan’s two examples locate the obstacle in the recipient’s prohibition. The Gemara contrasts a dog.
MODEL: Test only this proposed explanation, with access and other conditions fixed.
-/
namespace Talmud.RecipientObstacle
open Catalog

def test (v : Person) (recipientForbidden supplied : Prop) := v=«rabbi-natan-habavli» ∧ recipientForbidden ∧ supplied

theorem contrast (r s : Prop) :
    (s ∧ ¬test «rabbi-natan-habavli» r s) ↔ s ∧ ¬r := by
  simp [test] at * <;> grind

theorem distinguish (a b s : Prop) :
    ¬(test «rabbi-natan-habavli» a s ↔ test «rabbi-natan-habavli» b s) ↔ s ∧ ¬(a ↔ b) := by
  simp [test] at * <;> grind

end Talmud.RecipientObstacle
