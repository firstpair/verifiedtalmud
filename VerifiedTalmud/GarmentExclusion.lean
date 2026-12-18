import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GarmentExclusion
open Catalog

/- SOURCE: Yoma 73a:3–5.
MODELING: Test Abaye’s explanation for a bar on service in either outfit. Assume only the two stated barriers in this model. The later consultation question is distinct. -/

def blocked (p : Person) (high rivalry demotion : Prop) :=
  p = abaye ∧ ((high ∧ rivalry) ∨ (¬ high ∧ demotion))

def attribution5 : List String := ["אמר", "ליה", "רב", "אדא", "בר", "אבא", "לרבא", "והאי", "תנא", "דלית", "ליה", "איבה", "ולא", "קא", "משמש"]

def participant (p : Person) : Bool :=
  if p = «rav-adda-b-abba» then decide ((attribution5.drop 2).take 4 = ["רב", "אדא", "בר", "אבא"]) else
  if p = «rava» then decide ((attribution5.drop 6).take 1 = ["לרבא"]) else
  false

theorem both (r d : Prop) :
    (participant «rav-adda-b-abba» = true ∧
     participant «rava» = true) ∧
    ((∀ high : Prop, blocked abaye high r d) ↔ r ∧ d) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have a := h True
    have b := h False
    simp [blocked] at a b
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩ high
    simp [blocked,a,b]
    exact Classical.em _

theorem missing (d : Prop) :
    (participant «rav-adda-b-abba» = true ∧
     participant «rava» = true) ∧
    (¬ blocked abaye True False d ∧ ¬ ∀ high : Prop, blocked abaye high False d) := by
  refine ⟨by decide, ?_⟩
  rw [(both False d).2]
  simp [blocked]

theorem asymmetric (r d : Prop) :
    (participant «rav-adda-b-abba» = true ∧
     participant «rava» = true) ∧
    (¬ (blocked abaye True r d ↔ blocked abaye False r d) ↔ ¬ (r ↔ d)) := by
  refine ⟨by decide, ?_⟩
  simp [blocked]

end Talmud.GarmentExclusion
