import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 96b:15. Rav Ḥilkiya son of Rav Avya challenges the suggested inference about death. Two readings with different death rules agree on mere weakening, assuming the same cause. Rava extends the exemption to death from the work for which the animal was borrowed. Model this particular defense, leaving other causes open. -/
namespace Talmud.WeakeningThroughTheBorrowedWork
open Catalog

def words : List String := ["איבעיא", "להו", "כחש", "בשר", "מחמת", "מלאכה", "מאי"]

def context96bp16 : List String := ["אמר", "ליה", "ההוא", "מרבנן", "ורב", "חלקיה", "בריה", "דרב", "אויא", "שמיה", "מכלל", "דכי", "מתה", "מחמת", "מלאכה", "מחייב", "נימא", "לאו", "לאוקמא", "בכילתא", "שאילתה"]
def context96bp17 : List String := ["אלא", "אמר", "רבא", "לא", "מיבעיא", "כחש", "בשר", "מחמת", "מלאכה", "דפטור", "אלא", "אפי'", "מתה", "מחמת", "מלאכה", "נמי", "פטור", "דאמר", "ליה", "לאו", "לאוקמא", "בכילתא", "שאילתה"]
def withinUse (ordinary causedByWork : Bool) := ordinary && causedByWork
def excuse (covered death includeDeath : Bool) := covered && (!death || includeDeath)
def inPassage (p : Person) : Bool :=
  if p = «rav-hilkiya-son-of-rav-avya» then decide ((context96bp16.drop 4).take 5 = ["ורב", "חלקיה", "בריה", "דרב", "אויא"]) else
  if p = «rava» then decide ((context96bp17.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (useCase : Bool) :
    (inPassage «rav-hilkiya-son-of-rav-avya» = true ∧
     (words.drop 0).take 7 = ["איבעיא", "להו", "כחש", "בשר", "מחמת", "מלאכה", "מאי"]) ∧
    (((context96bp16.drop 10).take 6 = ["מכלל", "דכי", "מתה", "מחמת", "מלאכה", "מחייב"]) ∧ (excuse useCase false true = excuse useCase false false ∧ (excuse useCase true true ≠ excuse useCase true false ↔ useCase = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases useCase <;> decide

theorem consequence (ordinary cause died : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 5 = ["כחש", "בשר", "מחמת", "מלאכה", "מאי"]) ∧
    (((context96bp17.drop 11).take 6 = ["אפי'", "מתה", "מחמת", "מלאכה", "נמי", "פטור"]) ∧ (excuse (withinUse ordinary cause) died true = true ↔ ordinary = true ∧ cause = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases ordinary <;> cases cause <;> cases died <;> decide

end Talmud.WeakeningThroughTheBorrowedWork
