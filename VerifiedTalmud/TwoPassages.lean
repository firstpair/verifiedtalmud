import VerifiedTalmud.Catalog

namespace Talmud.TwoPassages
open Catalog

/- SOURCE: Megillah 15a:15.
MODELING: Treat the two interpretations of Mordecai’s passing as competing textual explanations, without assuming the underlying events are incompatible. -/

def fastReading (p : Person) (fast : Prop) := p=rav ∧ fast

def streamReading (p : Person) (crossed : Prop) := p=«shmuel-(amora)» ∧ crossed

theorem distinguishingEvidence (fast : Prop) (crossed : Prop) : fastReading rav fast ∧ ¬streamReading «shmuel-(amora)» crossed ↔ fast ∧ ¬crossed := by
  unfold fastReading streamReading at *
  grind

theorem jointPossibility  : fastReading rav True ∧ streamReading «shmuel-(amora)» True := by
  unfold fastReading streamReading at *
  grind

end Talmud.TwoPassages
