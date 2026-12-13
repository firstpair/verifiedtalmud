import VerifiedTalmud.Catalog

namespace Talmud.CorroborationSearch
open Catalog

/- SOURCE: Pesachim 39a:7.
MODELING: Eliezer’s reported ruling on arkablim. Separate the initial failed search for corroboration from subsequent agreement. Do not identify which Eliezer ben Yaakov. -/

def support (p : Person) (pupil : Prop) (later : Prop) := p=Person.eliezer ∧ (pupil ∨ later)

theorem searchBoundary (pupil : Prop) (later : Prop) : ¬pupil → (support Person.eliezer pupil later ↔ later) := by
  unfold support at *
  grind

theorem sourceIndependence (pupil : Prop) (later : Prop) : support Person.eliezer pupil later ∧ ¬support Person.eliezer pupil False ↔ later ∧ ¬pupil := by
  unfold support at *
  grind

end Talmud.CorroborationSearch
