import VerifiedTalmud.Catalog

namespace Talmud.ReaderStandingAlone
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 4:1:3.
MODELING: Compare honor of the scroll with honor of the congregation in the reader's private case. Model the latter as operating only in public. -/

def scroll (stand : Prop) := stand

def publicHonor (audience : Prop) (stand : Prop) := stand ↔ audience

theorem scopeOfAPublicReport (audience : Prop) (stand : Prop) : (scroll stand ↔ publicHonor audience stand) ↔ audience := by
  unfold scroll publicHonor at *
  grind

theorem decidingByNonobligation (audience : Prop) (stand : Prop) : ¬stand → ((scroll stand ∨ publicHonor audience stand) ↔ ¬audience) := by
  unfold scroll publicHonor at *
  grind

end Talmud.ReaderStandingAlone
