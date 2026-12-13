import VerifiedTalmud.Catalog

namespace Talmud.ReciterCritique
open Catalog

/- SOURCE: Sotah 22a:7.
MODELING: Model Rabbi Yehoshua’s restriction to reciters who rule on the strength of memorized mishnayot. Teaching alone is not that conduct. -/

def critique (p : Person) (recites : Prop) (rulesFromText : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ recites ∧ rulesFromText

theorem overbroadBlame (recites : Prop) (rulesFromText : Prop) : recites ∧ ¬critique «rabbi-yehoshua-b-hananyah» recites rulesFromText ↔ recites ∧ ¬rulesFromText := by
  unfold critique at *
  grind

theorem teachingDistinction (recites : Prop) (rulesFromText : Prop) (teaches : Prop) : recites → ((teaches ↔ critique «rabbi-yehoshua-b-hananyah» recites rulesFromText) ↔ (teaches ↔ rulesFromText)) := by
  unfold critique at *
  grind

end Talmud.ReciterCritique
