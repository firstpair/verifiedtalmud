import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 14b:8. Rav Pappa contrasts rocky ground with fruit trees (14b:10).
MODEL: Two properties, capacity for produce and ancestral land status. Test only the minimum holding period and automatic return if unredeemed.
-/
namespace Talmud.RockAndTree
open Catalog

def passes (v : Person) (fruit : Prop) (years : Nat) : Prop :=
  v = «rav-pappa» ∧ (fruit → 2 ≤ years)

def returnsAtJubilee (v : Person) (land : Prop) := v = «rav-pappa» ∧ land

theorem separates (n : Nat) :
    (passes «rav-pappa» False n ∧ ¬ passes «rav-pappa» True n) ↔ n < 2 := by
  simp [passes]

theorem noPrediction (n : Nat) :
    (passes «rav-pappa» False n ↔ passes «rav-pappa» True n) ∧
    ¬ (returnsAtJubilee «rav-pappa» True ↔ returnsAtJubilee «rav-pappa» False)
      ↔ 2 ≤ n := by
  simp [passes, returnsAtJubilee]

end Talmud.RockAndTree
