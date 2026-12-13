import VerifiedTalmud.Catalog

namespace Talmud.NearAndEnclosed
open Catalog

/- SOURCE: Gittin 4a:8–12.
MODELING: Compare the geographic extension of Rabban Gamliel and Rabbi Eliezer under either explanation. Nearby means merely adjacent and enclosed denotes the further disputed class. -/

def middle (p : Person) (nearby : Prop) (declares : Prop) := p=«rabban-gamliel» ∧ (declares ↔ nearby)

def last (p : Person) (nearby : Prop) (enclosed : Prop) (declares : Prop) := p=Person.eliezer ∧ (declares ↔ nearby ∨ enclosed)

theorem separatingLocality (nearby : Prop) (enclosed : Prop) (declares : Prop) : ¬(middle «rabban-gamliel» nearby declares ↔ last Person.eliezer nearby enclosed declares) ↔ enclosed ∧ ¬nearby := by
  unfold middle last at *
  grind

theorem sharedExemption (nearby : Prop) (enclosed : Prop) (declares : Prop) : ¬declares → (middle «rabban-gamliel» nearby declares ∧ last Person.eliezer nearby enclosed declares ↔ ¬nearby ∧ ¬enclosed) := by
  unfold middle last at *
  grind

end Talmud.NearAndEnclosed
