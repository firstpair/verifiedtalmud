import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 112b:4-5. Rabbi Yose bar Hanina transmits urgent exceptions to the objection against hearing witnesses in a litigant’s absence.
MODEL: Compare two possible scopes of summons and nonappearance s, broad g or restricted to travel t. Variables p and i are illness of claimant and witnesses. Treat the listed grounds as sufficient within this comparison.
-/
namespace Talmud.UrgentAbsentTestimony
open Catalog

def test (v : Person) (g s p i t : Prop) := v=«rabbi-yose-b-chanina» ∧ ((p ∨ i ∨ t) ∧ ((g ∨ ¬(p ∨ i)) → s))

theorem criterion (s p i t : Prop) :
    test «rabbi-yose-b-chanina» False s p i t ∧ ¬test «rabbi-yose-b-chanina» True s p i t ↔ ¬s ∧ (p ∨ i) := by
  simp [test] at * <;> grind

theorem boundary (g s : Prop) :
    test «rabbi-yose-b-chanina» g s False False True ∧ ¬test «rabbi-yose-b-chanina» g s False False False ↔ s := by
  simp [test] at * <;> grind

end Talmud.UrgentAbsentTestimony
