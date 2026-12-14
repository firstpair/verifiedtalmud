import VerifiedTalmud.Catalog

namespace Talmud.UnmentionedCompanion
open Catalog

/- SOURCE: Gittin 5b:3–6.
MODELING: Compare the initial expertise explanation of the ruling to Shimon bar Abba with the later reply using a second agent. Use absence of a declaration as the observed outcome. -/

def first (p : Person) (expert : Prop) (declare : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (declare ↔ ¬expert)

def answer (p : Person) (second : Prop) (declare : Prop) := p=«rabbi-shimon-b-abba» ∧ second ∧ ¬declare

theorem compatibleReadings (expert : Prop) (second : Prop) (declare : Prop) : answer «rabbi-shimon-b-abba» second declare → (first «rabbi-yehoshua-b-levi» expert declare ↔ expert) := by
  unfold first answer at *
  grind

theorem whyExemptionCannotIdentifyCause (expert : Prop) (second : Prop) (declare : Prop) : answer «rabbi-shimon-b-abba» second declare → ¬expert → ¬declare ∧ ¬first «rabbi-yehoshua-b-levi» expert declare := by
  unfold first answer at *
  grind

end Talmud.UnmentionedCompanion
