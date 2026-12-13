import VerifiedTalmud.Catalog

namespace Talmud.FastDayBlessing
open Catalog

/- SOURCE: Taanit 26b:10–12.
MODELING: Compare Meir’s present risk, Judah’s ordinary risk, and Yose’s restriction of the latter decree to daily prayers. Model only this objection to blessing. -/

def meir (p : Person) (risk : Prop) := p=«rabbi-meir» ∧ ¬risk

def judah (p : Person) (ordinaryRisk : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ¬ordinaryRisk

def yose (p : Person) (ordinaryRisk : Prop) (daily : Prop) := p=«rabbi-yose-b-chalafta» ∧ ¬(ordinaryRisk ∧ daily)

theorem closingPrayer (risk : Prop) (ordinaryRisk : Prop) (daily : Prop) : meir «rabbi-meir» risk → (yose «rabbi-yose-b-chalafta» ordinaryRisk daily ∧ ¬judah «rabbi-yehudah-b-ilai» ordinaryRisk ↔ ordinaryRisk ∧ ¬daily) := by
  unfold meir judah yose at *
  grind

theorem afternoonContrast (risk : Prop) (ordinaryRisk : Prop) (daily : Prop) : ¬risk → ordinaryRisk → daily → meir «rabbi-meir» risk ∧ ¬yose «rabbi-yose-b-chalafta» ordinaryRisk daily ∧ ¬judah «rabbi-yehudah-b-ilai» ordinaryRisk := by
  unfold meir judah yose at *
  grind

end Talmud.FastDayBlessing
