import VerifiedTalmud.Catalog

namespace Talmud.DebtClauses
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 1:6:1.
MODELING: Count separate found notes, each with or without an express recourse clause. Apply Meir’s return test independently to each and compare it with the Sages’ refusal. No amount or actual foreclosure is inferred. -/

def returns (p : Person) (total clauses : Nat) :=
  if p = «rabbi-meir» then total - clauses else 0

theorem disagreement (n k : Nat) :
    0 < returns «rabbi-meir» n k ↔ k < n := by
  simp [returns]
  omega

theorem unknown (n known unresolved : Nat) (h : known+unresolved ≤ n) (r : Nat) :
    (∃ x ≤ unresolved, returns «rabbi-meir» n (known+x) = r)
      ↔ n-known-unresolved ≤ r ∧ r ≤ n-known := by
  simp only [returns,eq_self,ite_true]
  constructor
  · rintro ⟨_,_,_⟩
    omega
  · intro k
    exact ⟨n-known-r,by omega,by omega⟩

theorem recover (n a b : Nat) (u : a ≤ n) (v : b ≤ n) :
    returns «rabbi-meir» n a = returns «rabbi-meir» n b ↔ a = b := by
  simp [returns]
  <;> omega

end Talmud.DebtClauses
