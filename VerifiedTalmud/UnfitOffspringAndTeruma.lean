import VerifiedTalmud.Catalog
/-! 70a:6–8. The first flag marks that she has offspring, the second that the child is fit. “And she has no child” at all teaches that even an unfit child counts. The first flag marks that grandchildren are like children, the second a verse. Grandchildren are like children, so the grandchild counts without the verse. -/
namespace Talmud.UnfitOffspringAndTeruma
open Catalog

def paragraph6 : List String := ["ממזר", "פוסל", "ומאכיל:", "ת\"ר", "(ויקרא", "כב,", "יג)", "וזרע", "אין", "לה", "אין", "לי", "אלא", "זרעה", "זרע", "זרעה", "מנין", "ת\"ל", "וזרע", "אין", "לה", "מכל", "מקום"]
def paragraph7 : List String := ["אין", "לי", "אלא", "זרע", "כשר", "זרע", "פסול", "מנין", "ת\"ל", "וזרע", "אין", "לה", "עיין", "עלה"]
def paragraph8 : List String := ["והא", "אפיקתיה", "לזרע", "זרעה", "זרע", "זרעה", "לא", "איצטריך", "קרא", "בני", "בנים", "הרי", "הן", "כבנים", "כי", "איצטריך", "קרא", "לזרע", "פסול"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev disqualifies (hasOffspring : Bool) (fit : Bool) : Bool := hasOffspring
abbrev grandchildCounts (childrenOfChildren : Bool) (verse : Bool) : Bool := childrenOfChildren || verse

theorem textualCase (f : Bool) :
    ((words.drop 28).take 3 = ["זרע", "פסול", "מנין"]) ∧
    (disqualifies true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (v : Bool) :
    ((words.drop 46).take 5 = ["בני", "בנים", "הרי", "הן", "כבנים"]) ∧
    (grandchildCounts true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.UnfitOffspringAndTeruma
