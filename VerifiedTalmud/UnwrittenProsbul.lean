import VerifiedTalmud.Catalog

namespace Talmud.UnwrittenProsbul
open Catalog

/- SOURCE: Gittin 36b:10.
MODELING: Model Rav Nahman's proposed strengthening rather than an enacted rule. Count otherwise eligible debts with and without an actual prosbul. Assume these groups partition the portfolio. -/

def proposal (p : Person) (written : Nat) (unwritten : Nat) (total : Nat) (covered : Nat) := p=«rav-nachman-b-yaakov» ∧ total=written+unwritten ∧ covered=total

def oldCoverage (written : Nat) (covered : Nat) := covered=written

theorem gainInCoverage (written : Nat) (unwritten : Nat) (total : Nat) (covered : Nat) : proposal «rav-nachman-b-yaakov» written unwritten total covered → covered-written=unwritten ∧ (oldCoverage written covered ↔ unwritten=0) := by
  unfold proposal oldCoverage at *
  grind

theorem whenTheGainDominates (written : Nat) (unwritten : Nat) (total : Nat) (covered : Nat) : proposal «rav-nachman-b-yaakov» written unwritten total covered → (covered<2*(covered-written) ↔ written<unwritten) := by
  unfold proposal at *
  grind

end Talmud.UnwrittenProsbul
