import VerifiedTalmud.Catalog
/-! 41a:10–13. Known marks a previously worshipped source. Form means a hand or foot of the kind singled out in the Mishnah. Compare the readings at this stage of the argument. The answer explains the broad wording by the contrast in the final clause. The next question asks why that clause applies. -/
namespace Talmud.ShmuelAndTheUnidentifiedFragments
open Catalog

def paragraph10 : List String := ["מתני׳", "המוצא", "שברי", "צלמים", "הרי", "אלו", "מותרין", "מצא", "תבנית", "יד", "או", "תבנית", "רגל", "הרי", "אלו", "אסורין", "מפני", "שכיוצא", "בהן", "נעבד:"]
def paragraph11 : List String := ["גמ׳", "אמר", "שמואל", "אפי'", "שברי", "עבודת", "כוכבים", "והאנן", "תנן", "שברי", "צלמים"]
def paragraph12 : List String := ["ה\"ה", "דאפי'", "שברי", "עבודת", "כוכבים", "והא", "דקתני", "שברי", "צלמים", "משום", "דקבעי", "למיתנא", "סיפא", "מצא", "תבנית", "יד", "תבנית", "רגל", "הרי", "אלו", "אסורין", "מפני", "שכיוצא", "בהן", "נעבד"]
def paragraph13 : List String := ["תנן", "מצא", "תבנית", "יד", "תבנית", "רגל", "הרי", "אלו", "אסורין", "מפני", "שכיוצא", "בו", "נעבד", "אמאי"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev permitted (broad known form : Bool) := !form && (broad || !known)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 22).take 1 = ["שמואל"]) else
  false

theorem textualCase (k f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 6 = ["המוצא", "שברי", "צלמים", "הרי", "אלו", "מותרין"] ∧
     (words.drop 21).take 6 = ["אמר", "שמואל", "אפי'", "שברי", "עבודת", "כוכבים"]) ∧
    (permitted true k f ≠ permitted false k f ↔ k = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases f <;> decide

theorem consequence (b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 40).take 4 = ["משום", "דקבעי", "למיתנא", "סיפא"] ∧
     (words.drop 44).take 8 = ["מצא", "תבנית", "יד", "תבנית", "רגל", "הרי", "אלו", "אסורין"]) ∧
    (permitted b false false = true ∧ permitted b false true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ShmuelAndTheUnidentifiedFragments
