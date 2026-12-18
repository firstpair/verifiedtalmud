import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FixedOverride
open Catalog
set_option autoImplicit false

def overrideTest (f t s : Prop) := ((t ↔ f) ∧ (s ↔ f))

def attribution9 : List String := ["ואמר", "לו", "רבי", "יעקב", "קרבן", "צבור", "כללא", "הוא", "והלא", "פר", "העלם", "דבר", "של", "צבור", "ושעירי", "עבודת", "כוכבים", "וחגיגה", "דקרבן", "צבור", "הוא", "ואין", "דוחין", "לא", "את", "השבת", "ולא", "את", "הטומאה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-qorshai» then decide ((attribution9.drop 2).take 2 = ["רבי", "יעקב"]) else
  false

theorem same (f t s : Prop) (h : overrideTest f t s) : (participant «rabbi-yaakov-b-qorshai» = true) ∧
    ((s ↔ t) ∧ (¬t → ¬f)) := by
  refine ⟨by decide, ?_⟩
  unfold overrideTest at *
  grind

theorem mismatch (f c : Prop) : (participant «rabbi-yaakov-b-qorshai» = true) ∧
    ((overrideTest f c c ↔ (f ↔ c)) ∧ (¬ overrideTest f True True ↔ ¬f)) := by
  refine ⟨by decide, ?_⟩
  unfold overrideTest at *
  grind

end Talmud.FixedOverride
