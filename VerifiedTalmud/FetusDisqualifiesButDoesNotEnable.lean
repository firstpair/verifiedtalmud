import VerifiedTalmud.Catalog
/-! 67a:4–6. The first flag marks the fetus’s share in the slaves, the second that the heir is born. The unborn heir disqualifies but does not enable. A born child enables eating; an unborn one does not. Once born, the share no longer blocks. -/
namespace Talmud.FetusDisqualifiesButDoesNotEnable
open Catalog

def paragraph4 : List String := ["מתני׳", "בת", "ישראל", "שניסת", "לכהן", "ומת", "והניחה", "מעוברת", "לא", "יאכלו", "עבדיה", "בתרומה", "מפני", "חלקו", "של", "עובר", "שהעובר", "פוסל", "ואינו", "מאכיל", "דברי", "ר'", "יוסי"]
def paragraph5 : List String := ["אמרו", "לו", "מאחר", "שהעדת", "לנו", "על", "בת", "ישראל", "לכהן", "אף", "בת", "כהן", "לכהן", "ומת", "והניחה", "מעוברת", "לא", "יאכלו", "עבדיה", "בתרומה", "מפני", "חלקו", "של", "עובר:"]
def paragraph6 : List String := ["גמ׳", "איבעיא", "להו", "טעמא", "דרבי", "יוסי", "משום", "דקסבר", "עובר", "במעי", "זרה", "זר", "הוא", "או", "דלמא", "ילוד", "מאכיל", "שאינו", "ילוד", "אינו", "מאכיל"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev slavesEat (fetusShare born : Bool) : Bool := !fetusShare || born

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 21).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 16).take 4 = ["שהעובר", "פוסל", "ואינו", "מאכיל"]) ∧
    (slavesEat true false = false ∧ slavesEat false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 62).take 6 = ["ילוד", "מאכיל", "שאינו", "ילוד", "אינו", "מאכיל"]) ∧
    (slavesEat f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FetusDisqualifiesButDoesNotEnable
