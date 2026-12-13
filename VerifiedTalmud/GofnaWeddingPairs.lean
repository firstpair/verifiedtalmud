import VerifiedTalmud.Catalog

namespace Talmud.GofnaWeddingPairs
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 4:5:16.
MODELING: Rabbi Yohanan's eighty pairs of priestly brothers married to eighty pairs of sisters. Count two marriages per pair of sibling pairs and leave separately excluded categories unnumbered. -/

def account (p : Person) (pairs : Nat) (listed : Nat) (others : Nat) (total : Nat) := p=«rabbi-yochanan-b-napacha» ∧ pairs=80 ∧ listed=2*pairs ∧ total=listed+others

theorem minimumMarriages (pairs : Nat) (listed : Nat) (others : Nat) (total : Nat) : account «rabbi-yochanan-b-napacha» pairs listed others total → 160≤total ∧ (total=160 ↔ others=0) := by
  unfold account at *
  grind

theorem recoveringTheRemainder (pairs : Nat) (listed : Nat) (others : Nat) (total : Nat) : account «rabbi-yochanan-b-napacha» pairs listed others total → (total<2*listed ↔ others<160) := by
  unfold account at *
  grind

end Talmud.GofnaWeddingPairs
