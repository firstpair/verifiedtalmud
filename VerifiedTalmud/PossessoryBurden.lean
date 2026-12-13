import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 159b:12-14. Rava’s two burden assignments are reconciled by the seller and buyer holding possession in different cases.
MODEL: Encode a binary dispute with exactly one possessor and proof on the party seeking to displace possession.
-/
namespace Talmud.PossessoryBurden
open Catalog

def test (v : Person) (buyerHolds buyerClaim : Prop) := v=«rava» ∧ ¬(buyerHolds ↔ buyerClaim)

theorem reversal (b c : Prop) :
    (test «rava» b c ↔ ¬test «rava» (¬b) c) := by
  simp [test] at * <;> grind

theorem reconstruction (a b c : Prop) (h : test «rava» a c) (k : test «rava» b c) :
    a ↔ b := by
  simp [test] at * <;> grind

end Talmud.PossessoryBurden
