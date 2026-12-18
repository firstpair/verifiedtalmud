import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.VariantChampion
open Catalog
set_option autoImplicit false

def names (p : Person) (q : Person) (r s : Prop) := p=«rav» ∧ q=«shmuel-(amora)» ∧ (r ↔ ¬s)

def attribution11 : List String := ["בני", "עמון", "באו", "בנצחונו", "של", "שובך", "כו'", "כתיב", "שובך", "וכתיב", "שופך", "רב", "ושמואל", "חד", "אמר", "שופך", "שמו", "ולמה", "נקרא", "שמו", "שובך", "שעשוי", "כשובך", "וחד", "אמר", "שובך", "שמו", "ולמה", "נקרא", "שמו", "שופך", "שכל", "הרואה", "אותו", "נשפך", "לפניו", "כקיתון"]

def participant (p : Person) : Bool :=
  if p = «shovach» then decide ((attribution11.drop 7).take 2 = ["כתיב", "שובך"]) else
  false

theorem alternatives (r s : Prop) (h : names «rav» «shmuel-(amora)» r s) : (participant «shovach» = true) ∧
    (names «rav» «shmuel-(amora)» s r ∧ ¬ names «rav» «shmuel-(amora)» r r) := by
  refine ⟨by decide, ?_⟩

  unfold names at *
  grind

theorem attribution (r : Prop) : (participant «shovach» = true) ∧
    ((names «rav» «shmuel-(amora)» r True ↔ ¬r) ∧ (names «rav» «shmuel-(amora)» r False ↔ r)) := by
  refine ⟨by decide, ?_⟩

  unfold names at *
  grind

end Talmud.VariantChampion
