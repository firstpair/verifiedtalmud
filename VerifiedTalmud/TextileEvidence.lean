import VerifiedTalmud.Catalog

namespace Talmud.TextileEvidence
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 9:5:1–3.
MODELING: Yose’s woven cord example gives fastening as the reason. Compare it with the distinction between tied and loose cords in the final paragraph. Model the common case of already qualifying material with fastening as the disputed step. Do not identify the anonymous transmitters. -/

def attached (p : Person) (worked tied : Prop) :=
  p=«rabbi-yose-b-chalafta» ∧ worked ∧ tied
def fits (worked tied loose : Prop) :=
  (tied → worked) ∧ (loose → ¬tied)

theorem exclusion (w t l : Prop) (h : fits w t l)
    (e : attached «rabbi-yose-b-chalafta» w t) : ¬l := by
  unfold attached at e
  unfold fits at h
  grind

theorem sameMaterial :
    ¬∃ f : Prop → Prop, ∀ w t l, fits w t l → (f w ↔ attached «rabbi-yose-b-chalafta» w t) := by
  rintro ⟨f,h⟩
  have a := h True True False (by simp [fits])
  have b := h True False True (by simp [fits])
  simp [attached] at a b
  contradiction

end Talmud.TextileEvidence
