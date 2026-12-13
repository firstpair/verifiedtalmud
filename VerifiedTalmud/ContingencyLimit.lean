import VerifiedTalmud.Catalog

namespace Talmud.ContingencyLimit
open Catalog

/- SOURCE: Yoma 13a:3–4.
MODELING: Judah considers at most one loss. The sages’ regress is modeled conditionally by allowing all finite losses, not as their actual planning rule. No marital arrangements are inferred. -/

def enough (p : Person) (available : Nat) :=
 ∀ losses : Nat, (p=«rabbi-yehudah-b-ilai» → losses≤1) → losses<available

theorem finiteCase (n : Nat) : enough «rabbi-yehudah-b-ilai» n ↔ 2≤n := by
  unfold enough
  constructor
  · intro h; exact h 1 (by decide)
  · intro h l k; have t := k rfl; omega

theorem regress (n : Nat) (h : enough «rabbi-yehudah-b-ilai» n) : ∃ k : Nat, 1<k ∧ ¬k<n := by
  have t := (finiteCase n).mp h
  exact ⟨n, by omega, by omega⟩

end Talmud.ContingencyLimit
