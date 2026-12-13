import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 35b:5. Joshua ben Kefusai requires two outsiders. Compare 35b:6 on independent priests under the proposed contrast with Meir.
MODEL: A priest's firstborn. Count only credible non-household witnesses, partitioned by priestly status. Hold all other evidence conditions fixed.
-/
namespace Talmud.MarketplaceWitnesses
open Catalog

def enough (v : Person) (lay priest : Nat) :=
  2 ≤ lay + (if v = «rabbi-yehoshua-b-kefusai» then priest else 0)

theorem contested (l p : Nat) :
    (enough «rabbi-yehoshua-b-kefusai» l p ∧ ¬ enough «rabbi-meir» l p) ↔
    (l = 0 ∧ 2 ≤ p) ∨ (l = 1 ∧ 1 ≤ p) := by
  simp [enough, «rabbi-yehoshua-b-kefusai», «rabbi-meir»]
  omega

theorem transfer (l p : Nat) (h : 0 < p) :
    enough «rabbi-yehoshua-b-kefusai» (l+1) (p-1) ↔ enough «rabbi-yehoshua-b-kefusai» l p := by
  simp [enough]
  omega

theorem decisive (l p : Nat) (_h : 0 < p) :
    (¬ enough «rabbi-meir» l p ∧ enough «rabbi-meir» (l+1) (p-1)) ↔ l = 1 := by
  simp [enough, «rabbi-yehoshua-b-kefusai», «rabbi-meir»]
  omega

end Talmud.MarketplaceWitnesses
