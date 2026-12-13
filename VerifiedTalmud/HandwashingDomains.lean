import VerifiedTalmud.Catalog

namespace Talmud.HandwashingDomains
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 8:2:9.
MODELING: Compare the scope of Samuel’s rule as reported by Yose bar bar Cahana with the closing extension. Do not infer a general rule from Rav’s personal practice. -/

def reported (p : Person) (ordinary : Prop) := p=«rebbi-yose-b-bar-cahana» ∧ ordinary

def extended (ordinary : Prop) (terumah : Prop) := ordinary ∨ terumah

theorem singleExtension (ordinary : Prop) (terumah : Prop) : extended ordinary terumah ∧ ¬reported «rebbi-yose-b-bar-cahana» ordinary ↔ terumah ∧ ¬ordinary := by
  unfold reported extended at *
  grind

theorem exhaustiveSplit (ordinary : Prop) (terumah : Prop) : (ordinary ↔ ¬terumah) → ((reported «rebbi-yose-b-bar-cahana» ordinary ↔ extended ordinary terumah) ↔ ordinary) := by
  unfold reported extended at *
  grind

end Talmud.HandwashingDomains
