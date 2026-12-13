import VerifiedTalmud.Catalog

namespace Talmud.NeboAndGad
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 1:10:6.
MODELING: Yehuda’s derivation for Moses. Territories use abstract identifiers. Distinct tribal holdings are assumed. No exact distance deduced from the approximate four mil. -/

def account (p : Person) (nebo : Nat) (death : Nat) (burial : Nat) (reuben : Nat) (gad : Nat) := p=«moses» ∧ nebo=reuben ∧ death=nebo ∧ burial=gad

theorem separatePlaces (nebo : Nat) (death : Nat) (burial : Nat) (reuben : Nat) (gad : Nat) : account «moses» nebo death burial reuben gad → reuben≠gad → death≠burial := by
  unfold account at *
  grind

theorem converseConstraint (nebo : Nat) (death : Nat) (burial : Nat) (reuben : Nat) (gad : Nat) : account «moses» nebo death burial reuben gad → (burial=nebo ↔ reuben=gad) := by
  unfold account at *
  grind

end Talmud.NeboAndGad
