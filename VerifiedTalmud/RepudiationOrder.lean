import VerifiedTalmud.Catalog

namespace Talmud.RepudiationOrder
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 13:4:1.
MODELING: The Mishnah distinguishes repudiation after divorce from divorce after repudiation. Assume the intervening events specified and distinct dates. No attribution of that sequence to the later priesthood comment. -/

def repudiationOrder (divorce : Nat) (refusal : Nat) := divorce<refusal

theorem criterion (divorce : Nat) (refusal : Nat) (h : divorce≠refusal) : ¬repudiationOrder divorce refusal ↔ refusal<divorce := by
  unfold repudiationOrder at *
  grind

theorem consequence (divorce : Nat) (refusal : Nat) (delay : Nat) : repudiationOrder (divorce+delay) refusal ↔ delay<refusal-divorce := by
  unfold repudiationOrder at *
  grind

/- SOURCE: Jerusalem Talmud Yevamot 13:4:1–2.
MODELING: Yohanan reports Yannai's distinction between possible aspersion after repudiation and judicial disqualification. Keep it separate from the writ disqualification in the Mishnah. -/

def priestlyConcern (p : Person) (refusal : Prop) (writ : Prop) (stigma : Prop) (barred : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((refusal → ¬barred) ∧ (writ → barred) ∧ (stigma → refusal))

theorem priestlyConcernCase (refusal : Prop) (writ : Prop) (stigma : Prop) (barred : Prop) (h : priestlyConcern «rabbi-yochanan-b-napacha» refusal writ stigma barred) (s : stigma) : ¬barred ∧ ¬writ := by
  unfold priestlyConcern at *
  grind

theorem priestlyConcernResult (refusal : Prop) (stigma : Prop) (barred : Prop) : priestlyConcern «rabbi-yochanan-b-napacha» refusal True stigma barred ↔ ¬refusal ∧ ¬stigma ∧ barred := by
  unfold priestlyConcern at *
  grind

end Talmud.RepudiationOrder
