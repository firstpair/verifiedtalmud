import VerifiedTalmud.Catalog

namespace Talmud.ReportAndDecision
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 6:2:6.
MODELING: Model Hiyya bar Abba's reported decision and the conflicting remembered ruling. Same means the rulings settle exactly the same binary question. -/

def decision (p : Person) (sages : Prop) := p=«rabbi-chiyya-b-abba» ∧ sages

def agreement (sages : Prop) (judah : Prop) (same : Prop) := same → (sages ↔ ¬judah)

theorem conflictLocalized (sages : Prop) (judah : Prop) (same : Prop) : decision «rabbi-chiyya-b-abba» sages → judah → (agreement sages judah same ↔ ¬same) := by
  unfold decision agreement at *
  grind

theorem scopeOfRememberedPractice (sages : Prop) (same : Prop) : decision «rabbi-chiyya-b-abba» sages → ¬same → ∀ b : Prop, agreement sages b same := by
  unfold decision agreement at *
  grind

end Talmud.ReportAndDecision
