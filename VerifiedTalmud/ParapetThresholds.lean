import VerifiedTalmud.Catalog

namespace Talmud.ParapetThresholds
open Catalog

/- SOURCE: Bava Batra 6b:8–10.
MODELING: Use handbreadths and a parameter for cubit size. Compare Shmuel's courtyard height with Rav Nahman's roof separation requirement in their respective settings. -/

def high (p : Person) (height : Nat) (cubit : Nat) := p=«shmuel-(amora)» ∧ 4*cubit≤height

def low (p : Person) (height : Nat) := p=«rav-nachman-b-yaakov» ∧ 10≤height

theorem intermediatePartitions (height : Nat) (cubit : Nat) : 3≤cubit → (¬(high «shmuel-(amora)» height cubit ↔ low «rav-nachman-b-yaakov» height) ↔ 10≤height ∧ height<4*cubit) := by
  unfold high low at *
  grind

theorem sixHandbreadths (height : Nat) (cubit : Nat) : cubit=6 → (low «rav-nachman-b-yaakov» height ∧ high «shmuel-(amora)» height cubit ↔ 14≤height-10) := by
  unfold high low at *
  grind

end Talmud.ParapetThresholds
