import VerifiedTalmud.Catalog

namespace Talmud.EzraPouring
open Catalog

/- SOURCE: Berakhot 22b:3–4.
MODELING: For the two healthy cases, distinguish the origin of the forty-se’ah immersion and the nine-kav pouring. Both are requirements in the discussion. Compare attribution to Ezra, not the measures themselves. -/

def instituted (speaker founder : Person) (pouring : Prop) :=
 founder=«ezra» ∧ (speaker=abaye ∨ ¬pouring)

theorem gap (p : Prop) : instituted abaye «ezra» p ∧ ¬instituted rava «ezra» p ↔ p := by
  have ne : rava≠abaye := by decide
  unfold instituted; grind

theorem both (p : Person) : instituted p «ezra» True ∧ instituted p «ezra» False ↔ p=abaye := by
  unfold instituted at *
  grind

end Talmud.EzraPouring
