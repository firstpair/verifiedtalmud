import VerifiedTalmud.Catalog
/-! 23b:3–4. First flag: Rabbi Yose HaGelili’s view; second: benefit from forbidden fat is permitted. If fat, punished by extirpation, is permitted for benefit, all the more the nerve. First flag: fat is released for wild animals; second: the nerve is released there too. Fat has a release the nerve lacks, so the inference is refuted. -/
namespace Talmud.BenefitFromTheSciaticNerve
open Catalog

def paragraph3 : List String := ["ור'", "יוסי", "הגלילי", "אשכחן", "חלב", "דשרייה", "רחמנא", "בהנאה", "אלא", "גיד", "נימא", "דאסור", "איבעית", "אימא", "הכי", "נמי", "דאסור", "איבעית", "אימא", "מייתי", "לה", "בק\"ו", "ומה", "חלב", "שענוש", "כרת", "מותר", "בהנאה", "גיד", "שאינו", "ענוש", "כרת", "לא", "כל", "שכן"]
def paragraph4 : List String := ["ור\"ש", "דאסר", "איכא", "למיפרך", "מה", "לחלב", "שכן", "הותר", "מכללו", "אצל", "חיה", "תאמר", "בגיד", "שלא", "הותר", "מכללו", "אצל", "חיה"]

def words : List String := paragraph3 ++ paragraph4
abbrev benefitAllowed (yoseView : Bool) (fatPermitted : Bool) : Bool := yoseView && fatPermitted
abbrev refuted (fatReleasedForWildAnimals : Bool) (nerveReleased : Bool) : Bool := fatReleasedForWildAnimals && !nerveReleased

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 1).take 2 = ["יוסי", "הגלילי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 35).take 1 = ["ור\"ש"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 22).take 6 = ["ומה", "חלב", "שענוש", "כרת", "מותר", "בהנאה"]) ∧
    (benefitAllowed true true = true ∧ benefitAllowed y false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 39).take 7 = ["מה", "לחלב", "שכן", "הותר", "מכללו", "אצל", "חיה"]) ∧
    (refuted true false = true ∧ refuted f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BenefitFromTheSciaticNerve
