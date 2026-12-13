import VerifiedTalmud.Catalog

namespace Talmud.ReportedMixture
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 9:1:12.
MODELING: Ammi’s reaction after a report in the study hall. Separate a duty of proactive search from action on reported information. -/

def practice (p : Person) (report : Prop) (respond : Prop) := p=«rabbi-ammi» ∧ report ∧ respond

def restraint (searches : Prop) := ¬searches

theorem noAutomaticSilence (searches : Prop) (report : Prop) (respond : Prop) : practice «rabbi-ammi» report respond → restraint searches → ¬(¬searches → ¬respond) := by
  unfold practice restraint at *
  grind

theorem discoveryPremise (searches : Prop) (report : Prop) (respond : Prop) : practice «rabbi-ammi» report respond → (¬restraint searches ↔ (report → searches)) := by
  unfold practice restraint at *
  grind

end Talmud.ReportedMixture
