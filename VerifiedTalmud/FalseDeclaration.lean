import VerifiedTalmud.Catalog

namespace Talmud.FalseDeclaration
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 5:5:14.
MODELING: Hila’s objection to falsely asserting performance. A lowered voice does not itself change the content of an assertion. -/

def offense (p : Person) (declared : Prop) (performed : Prop) := p=«rabbi-ila-jerusalem» ∧ declared ∧ ¬performed

theorem safeDeclaration (declared : Prop) (performed : Prop) : declared → (¬offense «rabbi-ila-jerusalem» declared performed ↔ performed) := by
  unfold offense at *
  grind

theorem selectiveVoices (performed : Prop) (quiet : Prop) : ¬performed → (offense «rabbi-ila-jerusalem» quiet performed ↔ quiet) := by
  unfold offense at *
  grind

end Talmud.FalseDeclaration
