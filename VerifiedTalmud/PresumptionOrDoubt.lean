import VerifiedTalmud.Catalog

namespace Talmud.PresumptionOrDoubt
open Catalog

/- SOURCE: Kiddushin 73a:8–10.
MODELING: Apply Rava's Torah-level distinction. A mobile case draws on the stated majority. A fixed case is doubtful, which cannot satisfy the definite exclusion. -/

def branches (p : Person) (fixed : Prop) (majority : Prop) (uncertain : Prop) := p=rava ∧ (fixed → uncertain) ∧ (¬fixed → majority)

def bar (majority : Prop) (uncertain : Prop) (barred : Prop) := barred → ¬uncertain ∧ ¬majority

theorem noExcludedBranch (fixed : Prop) (majority : Prop) (uncertain : Prop) (barred : Prop) : branches rava fixed majority uncertain → bar majority uncertain barred → ¬barred := by
  unfold branches bar at *
  grind

theorem whereDoubtIsNeeded (fixed : Prop) (majority : Prop) (uncertain : Prop) : branches rava fixed majority uncertain → ¬majority → fixed ∧ uncertain := by
  unfold branches at *
  grind

end Talmud.PresumptionOrDoubt
