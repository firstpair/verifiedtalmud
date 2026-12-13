import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 39b:4-6. Reish Lakish reports bar Kappara’s recurring three-year protest, also adopted by Rava.
MODEL: Count full three-year intervals after an initial protest. Keep the underlying claim unchanged.
-/
namespace Talmud.RenewedProtests
open Catalog

def renewals (v : Person) (years : Nat) :=
  if v=«bar-kappara» ∨ v=«rava» then years/3 else 0

theorem change (n : Nat) :
    renewals «rava» (n+1)=renewals «bar-kappara» n + 1 ↔ n%3=2 := by
  simp [renewals]; omega

theorem join (m n : Nat) :
    renewals «rava» (m+n)=renewals «rava» m+renewals «bar-kappara» n + (if 3≤m%3+n%3 then 1 else 0) := by
  simp [renewals]; split <;> omega

end Talmud.RenewedProtests
