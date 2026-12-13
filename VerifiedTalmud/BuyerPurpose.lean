import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 92b:1-3. Rav relies on the majority purchasing for plowing. Shmuel rejects this monetary inference.
MODEL: Assume no individual evidence and an unsuitable ox. A refund through this argument requires liquid resources.
-/
namespace Talmud.BuyerPurpose
open Catalog

def test (v : Person) (plow other : Nat) (funds : Prop) := v=«rav» ∧ funds ∧ other<plow

theorem separation (a b : Nat) (f : Prop) :
    (test «rav» a b f ∧ ¬test «shmuel-(amora)» a b f) ↔ f ∧ b<a := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem fragility (a b k : Nat) (_p : test «rav» a b True) :
    ¬test «rav» a (b+k) True ↔ a-b≤k := by
  simp [test] at *; omega

end Talmud.BuyerPurpose
