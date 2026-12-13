import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 19a:11. Rabbi Natan derives direct collection from the debtor of one’s debtor.
MODEL: Generalize the hundred-dinar example. Assume the maximal payment compatible with both balances and no other liens.
-/
namespace Talmud.ChainRecovery
open Catalog

def payment (v : Person) (owed asset : Nat) :=
  if v=«rabbi-natan-habavli» then min owed asset else 0

theorem residual (a b : Nat) :
    payment «rabbi-natan-habavli» a b + (a-b)=a ∧ payment «rabbi-natan-habavli» a b + (b-a)=b := by
  simp [payment]; omega

theorem partition (a b c : Nat) :
    payment «rabbi-natan-habavli» a (b+c)=payment «rabbi-natan-habavli» a b + payment «rabbi-natan-habavli» (a-payment «rabbi-natan-habavli» a b) c := by
  simp [payment]; omega

end Talmud.ChainRecovery
