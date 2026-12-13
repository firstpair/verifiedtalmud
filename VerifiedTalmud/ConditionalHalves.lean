import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 8:6:2. Abba bar Mamal invokes the conditional wording when the sons challenge him.
MODEL: Compare an initial half payment with the demand for return. No legal success is assumed.
-/
namespace Talmud.ConditionalHalves
open Catalog

def balances (v : Person) (n giveBack : Nat) :=
  v=«rebbi-abba-b-rebbi-mamal» ∧ giveBack≤n ∧
    n+giveBack + (n-giveBack) = 2*n

theorem target (n k : Nat) :
    (balances «rebbi-abba-b-rebbi-mamal» n k ∧ n+k=2*n) ↔ k=n := by
  simp [balances]; omega

theorem inequality (n k : Nat) (h : balances «rebbi-abba-b-rebbi-mamal» n k) :
    (n+k)-(n-k)=2*k := by
  simp [balances] at h; omega

end Talmud.ConditionalHalves
