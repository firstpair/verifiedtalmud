import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 17a:6. The total of fifteen matters, allowing compensation between kinds. Compare 17a:5.
MODEL: eligible goods only, in integer sela. Larger stated amounts are modeled as minima.
-/
namespace Talmud.GiftComposition
open Catalog

def enough (v : Person) (a b c : Nat) :=
  (v = «rabbi-meir» ∧ 15 ≤ a+b+c) ∨
  (v = «rabbi-yehudah-b-ilai» ∧ 30 ≤ a+b+c) ∨
  (v = «shimon-bar-yochai» ∧ 50 ≤ a+b+c)

theorem compensation (a b c : Nat) :
    enough «rabbi-meir» a b c ↔
      (5-a)+(5-b)+(5-c) ≤ (a-5)+(b-5)+(c-5) := by
  simp [enough,«rabbi-meir»,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»]
  omega

theorem partialTransfer (a b c d : Nat) (h : d ≤ a) :
    enough «rabbi-meir» (a-d) (b+d) c ↔ enough «rabbi-meir» a b c := by
  unfold enough
  rw [show a-d+(b+d)=a+b by omega]

theorem middleOnlyAboveMeir (a b c : Nat) :
    (enough «rabbi-meir» a b c ∧ enough «rabbi-yehudah-b-ilai» a b c ∧
      ¬enough «shimon-bar-yochai» a b c) ↔ 30 ≤ a+b+c ∧ a+b+c < 50 := by
  simp [enough,«rabbi-meir»,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»]
  omega

end Talmud.GiftComposition
