import VerifiedTalmud.Catalog

namespace Talmud.OverdueImmersion
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 2:5:6.
MODELING: Compare Hiyya bar Abba's teaching allowing either time after delay with the stricter report. Restrict to the stated menstruant case and the day versus night distinction. -/

def permissive (p : Person) (overdue : Prop) (day : Prop) (accepted : Prop) := p=«rabbi-chiyya-b-abba» ∧ (accepted ↔ ¬day ∨ overdue)

def strict (day : Prop) (accepted : Prop) := accepted ↔ ¬day

theorem disagreementWindow (overdue : Prop) (day : Prop) (accepted : Prop) : permissive «rabbi-chiyya-b-abba» overdue day accepted → (¬strict day accepted ↔ day ∧ overdue) := by
  unfold permissive strict at *
  grind

theorem readingTheObservation (overdue : Prop) (day : Prop) (accepted : Prop) : permissive «rabbi-chiyya-b-abba» overdue day accepted → accepted → day → overdue ∧ ¬strict day accepted := by
  unfold permissive strict at *
  grind

end Talmud.OverdueImmersion
