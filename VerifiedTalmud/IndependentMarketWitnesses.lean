import VerifiedTalmud.Catalog

namespace Talmud.IndependentMarketWitnesses
open Catalog

/- SOURCE: Bekhorot 35b:7–8.
MODELING: Use Ketina's required two outside witnesses for the doubtful firstborn. Eligible witnesses are available persons less anyone excluded. Extra counts additional eligible witnesses only. -/

def sufficient (p : Person) (available : Nat) (related : Nat) := p=«rav-ketina» ∧ related+2≤available

theorem totalHeadcountNotEnough (available : Nat) (related : Nat) : 2≤available → related≤available → (¬sufficient «rav-ketina» available related ↔ available-related≤1) := by
  unfold sufficient at *
  grind

theorem minimumSupplementation (available : Nat) (related : Nat) (extra : Nat) : related≤available → (sufficient «rav-ketina» (available+extra) related ↔ 2-(available-related)≤extra) := by
  unfold sufficient at *
  grind

end Talmud.IndependentMarketWitnesses
