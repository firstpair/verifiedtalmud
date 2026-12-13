import VerifiedTalmud.Catalog

namespace Talmud.SabbathDaylight
open Catalog

/- SOURCE: Sukkah 43a:8–9.
MODELING: Eliezer’s first-day preparation reading leaves the daylight restriction in force. Model the Sabbath obstacle and time only. -/

def window (p : Person) (day : Prop) (sabbath : Prop) (prepare : Prop) := p=Person.eliezer ∧ (day ∧ (¬sabbath ∨ prepare))

theorem criterion (day : Prop) (sabbath : Prop) : window Person.eliezer day sabbath True ∧ ¬window Person.eliezer day sabbath False ↔ day ∧ sabbath := by
  unfold window at *
  grind

theorem consequence (day : Prop) (sabbath : Prop) : ¬window Person.eliezer day sabbath True ↔ ¬day := by
  unfold window at *
  grind

end Talmud.SabbathDaylight
