import VerifiedTalmud.Catalog

namespace Talmud.EncumberedFieldSale
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 10:1:5.
MODELING: Hold sale before enforcement fixed. Interpret Aha's temporary sale as recognition only up to enforcement, contrasted with Yose's denial at every time. -/

def temporary (sale : Nat) (claim : Nat) (now : Nat) := sale≤now ∧ now<claim

def neverSale  := False

theorem observableDifference (sale : Nat) (claim : Nat) : (∃ t : Nat, temporary sale claim t ∧ ¬neverSale) ↔ sale<claim := by
  unfold temporary neverSale
  constructor
  · grind
  · intro h; exact ⟨sale, ⟨Nat.le_refl _, h⟩, id⟩

theorem witnessToTheInterval (sale : Nat) (claim : Nat) (now : Nat) : temporary sale claim now → now-sale+(claim-now)=claim-sale ∧ 0<claim-now := by
  unfold temporary at *
  grind

end Talmud.EncumberedFieldSale
