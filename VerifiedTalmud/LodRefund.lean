import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 4:3:1. Tarfon's rate and longer period at Lod.
MODEL: test rate and time gates only, no ruling on remedies above a
threshold. Price is positive. Compare returns within a single day.
-/
namespace Talmud.LodRefund
open Catalog

def passes (speaker : Person) (price excess time day : Nat) :=
  speaker = «rabbi-tarfon» ∧ price ≤ 3 * excess ∧ time ≤ day

def ordinary (p e t limit : Nat) := p ≤ 6 * e ∧ t ≤ limit

theorem extraTime (p e t d l : Nat) :
    (passes «rabbi-tarfon» p e t d ∧ ¬ordinary p e t l) ↔
      p ≤ 3*e ∧ l < t ∧ t ≤ d := by
  simp [passes,ordinary]
  omega

theorem lowerRate (p e t d l : Nat) (h : l ≤ d) :
    (ordinary p e t l ∧ ¬passes «rabbi-tarfon» p e t d) ↔
      3*e < p ∧ p ≤ 6*e ∧ t ≤ l := by
  simp [passes,ordinary]
  omega

theorem crossed (d l : Nat) (h : l < d) :
    (ordinary 24 4 l l ∧ ¬passes «rabbi-tarfon» 24 4 l d) ∧
    (passes «rabbi-tarfon» 24 8 d d ∧ ¬ordinary 24 8 d l) := by
  simp [ordinary,passes]
  omega

end Talmud.LodRefund
