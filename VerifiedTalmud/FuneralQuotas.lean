import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 29a:2. Shmuel bar Inya in Rav's name. Two readings of the horn contingent.
MODEL: Hired or available horn players count toward the total. They can attend without playing.
-/
namespace Talmud.FuneralQuotas
open Catalog

def enough (v : Person) (extra : Bool) (total players : Nat) :=
  v = «rebbi-samuel-b-inaya» ∧ 6000 ≤ players ∧ (if extra then 18000 else 12000) ≤ total

theorem disputed (n p : Nat) :
    enough «rebbi-samuel-b-inaya» false n p ∧ ¬ enough «rebbi-samuel-b-inaya» true n p ↔
    6000 ≤ p ∧ 12000 ≤ n ∧ n < 18000 := by
  simp [enough]; omega

theorem augmentation (n p k : Nat) (h : enough «rebbi-samuel-b-inaya» false n p) :
    enough «rebbi-samuel-b-inaya» true (n+k) p ↔ 18000-n ≤ k := by
  simp [enough] at *; omega

end Talmud.FuneralQuotas
