import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 55a:13-15. Rahava’s shoreline question survives the attempted analogy to sowing on opposite sides of a legal boundary.
MODEL: Use joint direction j and independently obligated domains a and b. Compare this candidate basis with a stricter test also demanding shared habitat h. The passage does not settle the question.
-/
namespace Talmud.ShorelineLiabilityAnalogy
open Catalog

def test (v : Person) (r j a b h : Prop) := v=«rahava» ∧ (j ∧ a ∧ b ∧ (r → h))

theorem criterion (j a b h : Prop) :
    test «rahava» False j a b h ∧ ¬test «rahava» True j a b h ↔ j ∧ a ∧ b ∧ ¬h := by
  simp [test] at * <;> grind

theorem boundary (r j h : Prop) :
    ¬test «rahava» r j True False h ∧ (test «rahava» r j True True h ↔ j ∧ (r → h)) := by
  simp [test] at * <;> grind

end Talmud.ShorelineLiabilityAnalogy
