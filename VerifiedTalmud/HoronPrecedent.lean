import VerifiedTalmud.Catalog

namespace Talmud.HoronPrecedent
open Catalog

/- SOURCE: Bava Batra 134a:1–5.
MODELING: Shammai invokes the precedent examined here. Use the sages’ necessary condition without turning the refutation of one objection into a universal sufficient test. -/

def test (p : Person) (gift : Prop) (canDedicate : Prop) := p=Person.shammai ∧ (¬canDedicate → ¬gift)

theorem necessaryPower (gift : Prop) (canDedicate : Prop) : test Person.shammai gift canDedicate → gift → canDedicate := by
  unfold test at *
  grind

theorem missingConverse  : test Person.shammai True True ∧ test Person.shammai False True := by
  unfold test at *
  grind

end Talmud.HoronPrecedent
