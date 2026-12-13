import VerifiedTalmud.Catalog

namespace Talmud.MaonGifts
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 2:6:13.
MODELING: Illustrate Yose’s homily with 24 gift categories allocated once each. Allow a residual category to test whether receiving nothing alone proves the charge. -/

def allocation (p : Person) (priest : Nat) (royal : Nat) (other : Nat) := p=«yose-from-maon» ∧ priest+royal+other=24

theorem missingInference (priest : Nat) (royal : Nat) (other : Nat) : allocation «yose-from-maon» priest royal other → priest=0 → (royal=24 ↔ other=0) := by
  unfold allocation at *
  grind

theorem converseTestimony (priest : Nat) (royal : Nat) (other : Nat) : allocation «yose-from-maon» priest royal other → royal=24 → priest=0 ∧ other=0 := by
  unfold allocation at *
  grind

end Talmud.MaonGifts
