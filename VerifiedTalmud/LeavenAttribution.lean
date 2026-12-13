import VerifiedTalmud.Catalog

namespace Talmud.LeavenAttribution
open Catalog

/- SOURCE: Jerusalem Talmud Orlah 2:6:4.
MODELING: Contrast Jeremiah’s attribution to Eliezer and Ila’s report of adopting the position. Practical instruction supports adoption on the passage’s premise about isolated opinions. -/

def attribution (p : Person) (authored : Prop) := p=«rabbi-yirmeyah» ∧ authored

def practice (p : Person) (adopted : Prop) := p=«rabbi-ila-jerusalem» ∧ adopted

def bridge (adopted : Prop) (instructed : Prop) := instructed → adopted

theorem evidenceForAdoption (adopted : Prop) (instructed : Prop) : bridge adopted instructed → instructed → practice «rabbi-ila-jerusalem» adopted := by
  unfold practice bridge at *
  grind

theorem authorshipIndependent (adopted : Prop) : practice «rabbi-ila-jerusalem» adopted → attribution «rabbi-yirmeyah» True ∧ ¬attribution «rabbi-yirmeyah» False := by
  unfold attribution practice at *
  grind

end Talmud.LeavenAttribution
