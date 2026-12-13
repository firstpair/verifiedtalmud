import VerifiedTalmud.Catalog

namespace Talmud.InnkeeperReply
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 16:9:2.
MODELING: Under Reish Lakish's restriction, a solicited response cannot count as spontaneous. Model the alternative analogy to a midwife as requiring immediacy. Hold the remaining conditions for each route fixed. -/

def innkeeperReply (p : Person) (asked : Prop) (immediate : Prop) (midwife : Prop) := p=«rabbi-shimon-b-lakish» ∧ (¬asked ∨ (immediate ∧ midwife))

theorem criterion (asked : Prop) (immediate : Prop) : innkeeperReply «rabbi-shimon-b-lakish» asked immediate True ∧ ¬innkeeperReply «rabbi-shimon-b-lakish» asked immediate False ↔ asked ∧ immediate := by
  unfold innkeeperReply at *
  grind

theorem consequence (asked : Prop) (midwife : Prop) : innkeeperReply «rabbi-shimon-b-lakish» asked True midwife ∧ ¬innkeeperReply «rabbi-shimon-b-lakish» asked False midwife ↔ asked ∧ midwife := by
  unfold innkeeperReply at *
  grind

end Talmud.InnkeeperReply
