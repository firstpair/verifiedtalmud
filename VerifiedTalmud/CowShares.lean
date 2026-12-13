import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma  5:1:3. Yannai distinguishes the external claim and reimbursement.
MODELING: following notes 9–11 take the admitted half claim as input.
The split benchmark uses half that claim capped at a quarter of calf
value. The recourse model uses that figure when fully collectible.
-/
namespace Talmud.CowShares
open Catalog

def share (claim calf : Nat) := min (claim / 2) (calf / 4)
def transfer (view : Person) (claim calf paid : Nat) :=
  view = «rabbi-yannai» ∧ paid ≤ share claim calf

theorem comparison (c v p : Nat) (h : transfer «rabbi-yannai» c v p) :
    (c - p) - (c - share c v) = share c v - p ∧
      c - p + p = c := by
  unfold transfer share at *
  omega

theorem fullSplit (c v p : Nat) (h : transfer «rabbi-yannai» c v p) :
    c - p = p ↔ c % 2 = 0 ∧ 2 * c ≤ v ∧ p = share c v := by
  unfold transfer share at *
  omega

theorem noRecourse (c v : Nat) :
    (∀ p, transfer «rabbi-yannai» c v p → c - p = c) ↔ c < 2 ∨ v < 4 := by
  unfold transfer share
  constructor
  · intro h
    have := h (min (c/2) (v/4)) ⟨rfl, Nat.le_refl _⟩
    omega
  · intro _ _ _
    omega

theorem failedRecovery (c v : Nat) (hc : 2 ≤ c) (hv : 4 ≤ v) :
    ∃ p, transfer «rabbi-yannai» c v p ∧ c - share c v < c - p := by
  refine ⟨0, ⟨rfl,Nat.zero_le _⟩, ?_⟩
  unfold share
  omega

end Talmud.CowShares
