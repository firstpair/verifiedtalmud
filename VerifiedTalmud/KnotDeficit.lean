import VerifiedTalmud.Catalog
/-! Jerusalem Gittin 8:10:1. Hold primary signatures fixed.
The two views concern who may fill the remaining gaps. Count distinct
additional signers and assume all other formalities are satisfied. -/
namespace Talmud.KnotDeficit
open Catalog

def fills (p : Person) (knots signed qualified others : Nat) :=
  signed < knots ∧
  ((p = «rabbi-shimon-b-nannas» ∧ knots ≤ signed+qualified+others) ∨ (p = «rabbi-akiva» ∧ knots ≤ signed+qualified))
theorem dispute (k s q o : Nat) : fills «rabbi-shimon-b-nannas» k s q o ∧ ¬fills «rabbi-akiva» k s q o ↔
    q < k-s ∧ k-s ≤ q+o := by
  simp [fills, show «rabbi-shimon-b-nannas» ≠ «rabbi-akiva» by decide, show «rabbi-akiva» ≠ «rabbi-shimon-b-nannas» by decide]
  omega
theorem inclusion (k s q o : Nat) (h : fills «rabbi-akiva» k s q o) : fills «rabbi-shimon-b-nannas» k s q o := by
  simp [fills, show «rabbi-akiva» ≠ «rabbi-shimon-b-nannas» by decide] at h
  exact ⟨h.1,.inl ⟨rfl,by omega⟩⟩
theorem oneShort (s q o : Nat) :
    fills «rabbi-shimon-b-nannas» (s+1) s q o ∧ ¬fills «rabbi-akiva» (s+1) s q o ↔ q = 0 ∧ 0 < o := by
  rw [dispute]
  omega
theorem required (k s q o : Nat) (h : s < k) :
    fills «rabbi-akiva» k s q o ↔ k-s ≤ q := by
  simp [fills,show «rabbi-akiva» ≠ «rabbi-shimon-b-nannas» by decide]
  omega

end Talmud.KnotDeficit
