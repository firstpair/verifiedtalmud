import VerifiedTalmud.Catalog

namespace Talmud.UnorderedReportsInterpretation
open Catalog

/- SOURCE: Sotah 42b:12.
MODELING: Take the Rav and Shmuel variant only. A flag denotes adopting the first recorded sense of the verse. Do not infer which sage took it or resolve the alternative attribution. -/

def variant (a b : Person) (x y : Prop) := a=rav ∧ b=«shmuel-(amora)» ∧ ((x ∧ ¬y) ∨ (y ∧ ¬x))

theorem linkedPositions (rFirst : Prop) (sFirst : Prop) : variant rav «shmuel-(amora)» rFirst sFirst → (rFirst ↔ ¬sFirst) := by
  unfold variant at *
  grind

theorem noPrivilegedDirection  : ∀ b : Prop, variant rav «shmuel-(amora)» b (¬b) := by
  unfold variant at *
  grind

end Talmud.UnorderedReportsInterpretation
