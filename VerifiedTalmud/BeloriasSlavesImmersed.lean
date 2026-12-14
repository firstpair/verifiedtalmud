import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 46a:3. The first flag marks immersion before their mistress, the second immersion for the sake of freedom. Slaves who immersed after her do not go free. -/
namespace Talmud.BeloriasSlavesImmersed
open Catalog

def words : List String := ["מתיב", "רב", "חסדא", "מעשה", "בבלוריא", "הגיורת", "שקדמו", "עבדיה", "וטבלו", "לפניה", "ובא", "מעשה", "לפני", "חכמים", "ואמרו", "קנו", "עצמן", "בני", "חורין", "לפניה", "אין", "לאחריה", "לא"]

abbrev freedBySelfImmersion (beforeMistress forFreedom : Bool) := beforeMistress && forFreedom

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["מתיב", "רב", "חסדא"]) else
  if p = «beloria-the-convert» then decide ((words.drop 4).take 2 = ["בבלוריא", "הגיורת"]) else
  false

theorem textualCase (b f : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «beloria-the-convert» = true ∧
     (words.drop 15).take 4 = ["קנו", "עצמן", "בני", "חורין"]) ∧
    (freedBySelfImmersion b f = true ↔ (b = true ∧ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «beloria-the-convert» = true ∧
     (words.drop 19).take 4 = ["לפניה", "אין", "לאחריה", "לא"]) ∧
    (freedBySelfImmersion false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BeloriasSlavesImmersed
