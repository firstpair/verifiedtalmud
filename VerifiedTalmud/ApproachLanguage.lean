import VerifiedTalmud.Catalog

namespace Talmud.ApproachLanguage
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 8:1:2.
MODELING: Haggai’s approach analogy uses the Levitical priests. Compare the passage's alternative Mosaic parallel when the first analogy is unavailable. Model textual grounds for the language requirement. -/

def approachLanguage (p : Person) (priests : Prop) (accepted : Prop) (moses : Prop) := p=«rabbi-haggai» ∧ ((priests ∧ accepted) ∨ moses)

theorem criterion (priests : Prop) (accepted : Prop) : approachLanguage «rabbi-haggai» priests accepted True ∧ ¬approachLanguage «rabbi-haggai» priests accepted False ↔ ¬priests ∨ ¬accepted := by
  unfold approachLanguage at *
  grind

theorem consequence (priests : Prop) (moses : Prop) : approachLanguage «rabbi-haggai» priests True moses ∧ ¬approachLanguage «rabbi-haggai» priests False moses ↔ priests ∧ ¬moses := by
  unfold approachLanguage at *
  grind

end Talmud.ApproachLanguage
