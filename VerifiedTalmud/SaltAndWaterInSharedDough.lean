import VerifiedTalmud.Catalog
/-! 38b:11–12. Abaye says it is a decree lest a woman make dough in partnership with her neighbours. The flag marks dough made in partnership. Rava says spices are added for taste, and taste is not nullified. The flag marks a spice; the model contrasts his reason with Abaye’s decree. -/
namespace Talmud.SaltAndWaterInSharedDough
open Catalog

def paragraph11 : List String := ["אביי", "אמר", "גזרה", "שמא", "תעשה", "עיסה", "בשותפות"]
def paragraph12 : List String := ["רבא", "אמר", "תבלין", "לטעמ'", "עבידי", "וטעמ'", "לא", "בטיל"]

def words : List String := paragraph11 ++ paragraph12
abbrev decree (p : Person) (partnershipDough : Bool) : Bool := decide (p = «abaye») && partnershipDough
abbrev tasteRemains (p : Person) (spice : Bool) : Bool := decide (p = «rava») && spice

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 7).take 1 = ["רבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 7 = ["אביי", "אמר", "גזרה", "שמא", "תעשה", "עיסה", "בשותפות"]) ∧
    (decree «abaye» d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 3 = ["רבא", "אמר", "תבלין"]) ∧
    (tasteRemains «rava» s = s ∧ decree «rava» s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SaltAndWaterInSharedDough
