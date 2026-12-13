import VerifiedTalmud.Catalog

namespace Talmud.SabbathParent
open Catalog

/- SOURCE: Bava Kamma 2a:8–9.
MODELING: Compare Eliezer’s two liabilities for a primary category and its own derivative with the one-liability benchmark. Aggregate independent such pairs and isolated categories in separate lapses. -/

def sabbathParent (p : Person) (pairs : Nat) (singles : Nat) (count : Nat) := p=Person.eliezer ∧ (count=2*pairs+singles)

theorem criterion (pairs : Nat) (singles : Nat) (count : Nat) (h : sabbathParent Person.eliezer pairs singles count) : count-(pairs+singles)=pairs := by
  unfold sabbathParent at *
  grind

theorem consequence (pairs : Nat) (singles : Nat) (count : Nat) (h : sabbathParent Person.eliezer pairs singles count) (k : Nat) (q : sabbathParent Person.eliezer k singles count) : k=pairs := by
  unfold sabbathParent at *
  grind

end Talmud.SabbathParent
