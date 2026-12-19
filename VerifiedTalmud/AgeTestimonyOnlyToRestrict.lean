import VerifiedTalmud.Catalog
/-! 48b:11. Model only the direction of the proposed effect in this baraita. Refusal is barred by the finding of adulthood and cannot be authorized by the contrary report alone. The finding of minority blocks ḥalitza. The report alone cannot establish the adult status needed to allow it. -/
namespace Talmud.AgeTestimonyOnlyToRestrict
open Catalog

def words : List String := ["אבל", "אין", "נאמנת", "לומר", "קטנה", "היא", "שתמאן", "וגדולה", "היא", "שתחלוץ"]

def context48bp10 : List String := ["כיצד", "גדולה", "היא", "שלא", "תמאן", "קטנה", "היא", "שלא", "תחלוץ"]
def wouldPermit (adult chalitza : Bool) := adult == chalitza
def relyHere (adult chalitza : Bool) := !wouldPermit adult chalitza

theorem textualCase (adult : Bool) :
    ((words.drop 1).take 6 = ["אין", "נאמנת", "לומר", "קטנה", "היא", "שתמאן"]) ∧
    ((context48bp10.drop 1).take 8 = ["גדולה", "היא", "שלא", "תמאן", "קטנה", "היא", "שלא", "תחלוץ"] ∧ (relyHere adult false = true ↔ adult = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases adult <;> decide

theorem consequence (adult : Bool) :
    ((words.drop 7).take 3 = ["וגדולה", "היא", "שתחלוץ"]) ∧
    ((context48bp10.drop 1).take 8 = ["גדולה", "היא", "שלא", "תמאן", "קטנה", "היא", "שלא", "תחלוץ"] ∧ (relyHere adult true = true ↔ adult = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases adult <;> decide

end Talmud.AgeTestimonyOnlyToRestrict
