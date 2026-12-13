import VerifiedTalmud.Catalog

namespace Talmud.PriestlyQuota
open Catalog

/- SOURCE: Megillah 23b:12–14.
MODELING: Compare minimum priestly quotas for a panel of ten. Additional priests may occupy unrestricted places. The derivation is left difficult. -/

def enough (p : Person) (priests others : Nat) :=
  p = «shmuel-(amora)» ∧ priests + others = 10 ∧ 1 ≤ priests
def alternate (priests others : Nat) := priests + others = 10 ∧ 5 ≤ priests

theorem gap (p o : Nat) :
    (enough «shmuel-(amora)» p o ∧ ¬ alternate p o) ↔
    p+o=10 ∧ 1 ≤ p ∧ p ≤ 4 := by
  simp [enough,alternate]
  <;> omega

theorem replacements (p o n : Nat) (h : enough «shmuel-(amora)» p o) (k : n ≤ o) :
    alternate (p+n) (o-n) ↔ 5-p ≤ n := by
  simp [enough,alternate] at *
  <;> omega

end Talmud.PriestlyQuota
