import VerifiedTalmud.Catalog

namespace Talmud.KoyAscertainmentVariant
open Catalog

/- SOURCE: Jerusalem Talmud Bikkurim 2:6:4.
MODELING: The displayed Hebrew שאיפשר suggests possible ascertainment while English uses impossibility. Compare both readings of Rav's exclusion condition, leaving the parenthesized negative in Eleazar's line undecided. -/

def surface (p : Person) (ascertainable : Prop) (pending : Prop) := p=rav ∧ (ascertainable → ¬pending)

def english (p : Person) (ascertainable : Prop) (pending : Prop) := p=rav ∧ (¬ascertainable → ¬pending)

theorem stableConclusion (ascertainable : Prop) (pending : Prop) : surface rav ascertainable pending ∧ english rav ascertainable pending ↔ ¬pending := by
  unfold surface english at *
  grind

theorem differentImplications (ascertainable : Prop) (pending : Prop) : pending → ((surface rav ascertainable pending ↔ ¬ascertainable) ∧ (english rav ascertainable pending ↔ ascertainable)) := by
  unfold surface english at *
  grind

end Talmud.KoyAscertainmentVariant
