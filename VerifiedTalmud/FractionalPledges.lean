import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 103a:5. The first opinion completes half a tenth and one and a half tenths. Rabbi Shimon exempts the irregular pledges.
MODEL: Compare independent instances of just these two forms. Use half-tenths as input and whole tenths as output.
-/
namespace Talmud.FractionalPledges
open Catalog

def test (v : Person) (small large : Nat) := if v=«shimon-bar-yochai» then 0 else small+2*large

theorem excess (s l : Nat) :
    2*(s+2*l-test «shimon-bar-yochai» s l)=(s+3*l)+(s+l) := by
  simp [test] at * <;> omega

theorem recover (s l n k : Nat) (h : n=s+l) (p : k=s+2*l-test «shimon-bar-yochai» s l) :
    l=k-n ∧ s=2*n-k := by
  simp [test] at * <;> omega

end Talmud.FractionalPledges
