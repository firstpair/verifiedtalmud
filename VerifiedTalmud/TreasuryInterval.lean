import VerifiedTalmud.Catalog

namespace Talmud.TreasuryInterval
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 11:5:5–7.
MODELING: Reconstruct Samuel bar Nahman’s proposed interruption between appointment under David and replacement under Solomon. Time is discrete, within the narrative. No historical dates or duration are fixed. -/

def replaced (p : Person) (start stop n : Nat) :=
 p=«king-solomon» ∧ start≤n ∧ n<stop
def atTreasury (p : Person) (start stop n : Nat) :=
 p=«king-david» ∧ start≤n ∧ n<stop

theorem breakExists (a b : Nat) : (∃ n, atTreasury «king-david» a b n) ↔ a<b := by
  unfold atTreasury
  constructor
  · rintro ⟨n,h⟩; omega
  · intro h; exact ⟨a,rfl,Nat.le_refl _,h⟩

theorem compatible (a b e n : Nat) (h : a < b) (k : b ≤ n) (j : n < e) : replaced «king-solomon» b e n ∧ atTreasury «king-david» a b a ∧ ¬atTreasury «king-david» a b n := by
  unfold replaced atTreasury at *
  grind

end Talmud.TreasuryInterval
