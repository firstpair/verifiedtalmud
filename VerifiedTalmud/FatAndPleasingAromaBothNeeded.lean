import VerifiedTalmud.Catalog
/-! 26a:10–12. The first flag marks a remnant that is burned on the altar, the second that it is part of the animal. With the animal part, the lobe of the liver or the kidneys suffice for sprinkling the blood. A meal offering is burned on the altar but is not part of the animal. “Fat” limits the rule to the animal, so a remaining meal offering does not allow sprinkling. -/
namespace Talmud.FatAndPleasingAromaBothNeeded
open Catalog

def paragraph10 : List String := ["ואשכחן", "חלב", "יותרת", "ושתי", "כליות", "מנלן", "דקתני", "ובמנחה", "אפילו", "כולה", "קיימת", "לא", "יזרוק", "מנחה", "הוא", "דלא", "יזרוק", "הא", "יותרת", "ושתי", "כליות", "יזרוק"]
def paragraph11 : List String := ["מנלן", "רבי", "יוחנן", "דידיה", "אמר", "לריח", "ניחוח", "כל", "שאתה", "מעלה", "לריח", "ניחוח"]
def paragraph12 : List String := ["ואיצטריך", "למכתב", "חלב", "ואיצטריך", "למיכתב", "לריח", "ניחוח", "דאי", "כתב", "חלב", "הוה", "אמינא", "חלב", "אין", "יותרת", "ושתי", "כליות", "לא", "כתב", "רחמנא", "ריח", "ניחוח", "ואי", "כתב", "רחמנא", "לריח", "ניחוח", "הוה", "אמינא", "אפילו", "מנחה", "כתב", "רחמנא", "חלב:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev sprinkle (burnedOnAltar partOfAnimal : Bool) : Bool := burnedOnAltar && partOfAnimal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 7 = ["לריח", "ניחוח", "כל", "שאתה", "מעלה", "לריח", "ניחוח"]) ∧
    (sprinkle b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 61).take 4 = ["הוה", "אמינא", "אפילו", "מנחה"]) ∧
    (sprinkle a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FatAndPleasingAromaBothNeeded
