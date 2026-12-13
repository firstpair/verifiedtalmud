import VerifiedTalmud.Catalog

namespace Talmud.FaithfulAdjective
open Catalog

/- SOURCE: Shabbat 10b:3.
MODELING: Rav’s permission for the language of faithfulness contrasted with the prohibition for a divine name. Attribute denotes a descriptor used only adjectivally. -/

def exampleRule (p : Person) (descriptor : Prop) (allowed : Prop) := p=rav ∧ descriptor ∧ allowed

def nameRule (name : Prop) (allowed : Prop) := name → ¬allowed

theorem noIdentification (name : Prop) (descriptor : Prop) (allowed : Prop) : exampleRule rav descriptor allowed → nameRule name allowed → ¬name := by
  unfold exampleRule nameRule at *
  grind

theorem overextension (name : Prop) (descriptor : Prop) (allowed : Prop) : exampleRule rav descriptor allowed → ¬name → nameRule name allowed ∧ ¬(descriptor → ¬allowed) := by
  unfold exampleRule nameRule at *
  grind

end Talmud.FaithfulAdjective
