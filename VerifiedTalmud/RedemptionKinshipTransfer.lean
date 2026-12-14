import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 54b:21-23. Rava uses the uncle in the redemption verse to restrict the relationship in the second verse.
MODEL: Model the shared category through the paternal branch alone, leaving room for another connection on the maternal side. The redemption classification and the transferred result are distinct flags.
-/
namespace Talmud.RedemptionKinshipTransfer
open Catalog

def test (v : Person) (p m r t : Prop) := v=«rava» ∧ ((r ↔ p) ∧ (t ↔ r) ∧ (p ∨ m))

theorem criterion (p m r t : Prop) (h : test «rava» p m r t) :
    (t ↔ p) ∧ (¬t → m) := by
  simp [test] at * <;> grind

theorem boundary (p m r t : Prop) (h : test «rava» p m r t) :
    test «rava» p (¬m) r t ↔ t := by
  simp [test] at * <;> grind

end Talmud.RedemptionKinshipTransfer
