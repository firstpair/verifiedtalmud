import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 52a:20. Ḥelbo transmits Rav Huna’s requirement of follicles at the roots. The alternate report considers follicles sufficient alone.
MODEL: Compare a visible pair with the follicle inference on the same two sites. Assume each occupied site has a follicle and omit all other status conditions.
-/
namespace Talmud.FollicleEvidence
open Catalog

def test (v : Person) (allowEmpty first second occupiedFirst occupiedSecond : Prop) := v=«rav-huna» ∧ first ∧ second ∧ (allowEmpty ∨ occupiedFirst ∧ occupiedSecond)

theorem criterion (a b x y : Prop) :
    test «rav-huna» True a b x y ∧ ¬test «rav-huna» False a b x y ↔ a ∧ b ∧ (¬x ∨ ¬y) := by
  simp [test] at * <;> grind

theorem boundary (a b x y : Prop) (_h : test «rav-huna» False a b x y) :
    test «rav-huna» True a b False y ∧ ¬test «rav-huna» False a b False y := by
  simp [test] at * <;> grind

end Talmud.FollicleEvidence
