import VerifiedTalmud.Catalog

namespace Talmud.AudibleRecitations
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 1:1:19.
MODELING: Compare a Shema-only reading of the cited tanna Yose with the reported extension to other recited obligations. Audibility is necessary only. -/

def limited (shema : Prop) (heard : Prop) (fulfilled : Prop) := shema → fulfilled → heard

def broad (p : Person) (heard : Prop) (fulfilled : Prop) := p=«rabbi-yose-b-chalafta» ∧ (fulfilled → heard)

theorem disputedInference (shema : Prop) (heard : Prop) (fulfilled : Prop) : limited shema heard fulfilled ∧ ¬broad «rabbi-yose-b-chalafta» heard fulfilled ↔ ¬shema ∧ fulfilled ∧ ¬heard := by
  unfold limited broad at *
  grind

theorem commonResult (shema : Prop) (heard : Prop) (fulfilled : Prop) : shema → (limited shema heard fulfilled ↔ broad «rabbi-yose-b-chalafta» heard fulfilled) := by
  unfold limited broad at *
  grind

end Talmud.AudibleRecitations
