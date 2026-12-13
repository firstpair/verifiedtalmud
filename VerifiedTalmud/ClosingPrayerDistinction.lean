import VerifiedTalmud.Catalog

namespace Talmud.ClosingPrayerDistinction
open Catalog

/- SOURCE: Shabbat 24b:1–3.
MODELING: Compare Rabbi Yehoshua ben Levi's closing service on a Sabbath fast with Rava's exceptional evening repetition. Mention means an obligation to include the coincident day. Model the proposed distinction by the origin of the service. -/

def closing (p : Person) (dayDuty : Prop) (mention : Prop) := p=«rabbi-yehoshua-b-levi» ∧ dayDuty ∧ mention

def evening (p : Person) (safety : Prop) (mention : Prop) := p=rava ∧ safety ∧ ¬mention

def uniform (dayDuty : Prop) (safety : Prop) (mention : Prop) := mention ↔ dayDuty ∨ safety

theorem counterexampleToUniformity (dayDuty : Prop) (safety : Prop) (mention : Prop) : evening rava safety mention → ¬uniform dayDuty safety mention := by
  unfold evening uniform at *
  grind

theorem narrowerReconciliation (dayDuty : Prop) (safety : Prop) (mention : Prop) : closing «rabbi-yehoshua-b-levi» dayDuty mention ∨ evening rava safety mention → ((mention ↔ dayDuty) ↔ ¬(evening rava safety mention ∧ dayDuty)) := by
  unfold closing evening at *
  grind

end Talmud.ClosingPrayerDistinction
