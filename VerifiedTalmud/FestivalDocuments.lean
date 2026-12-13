import VerifiedTalmud.Catalog

namespace Talmud.FestivalDocuments
open Catalog

/- SOURCE: Moed Katan 18b:6–7.
MODELING: Attempted evidence for Shmuel. Writing is allowed, but only an actual betrothal instrument would supply the proposed bridge to performance. -/

def support (p : Person) (writing : Prop) (actual : Prop) := p=«shmuel-(amora)» ∧ writing ∧ actual

def bridge (writing : Prop) (actual : Prop) (permission : Prop) := writing ∧ actual → permission

theorem conditionalSupport (writing : Prop) (actual : Prop) (permission : Prop) : support «shmuel-(amora)» writing actual → bridge writing actual permission → permission := by
  unfold support bridge at *
  grind

theorem dowryReading (writing : Prop) (actual : Prop) : writing → ¬actual → bridge writing actual False ∧ bridge writing actual True ∧ ¬support «shmuel-(amora)» writing actual := by
  unfold support bridge at *
  grind

end Talmud.FestivalDocuments
