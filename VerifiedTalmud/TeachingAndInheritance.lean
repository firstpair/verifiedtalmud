import VerifiedTalmud.Catalog
/-! 91b:18. Model Rav’s analogy by treating the student as an heir. The taught flag concerns only the teaching being withheld. For two students denied the same teaching, ask when the deprivation test reaches both. -/
namespace Talmud.TeachingAndInheritance
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "כל", "המונע", "הלכה", "מפי", "תלמיד", "כאילו", "גוזלו", "מנחלת", "אבותיו", "שנאמר", "(דברים", "לג,", "ד)", "תורה", "צוה", "לנו", "משה", "מורשה", "קהילת", "יעקב", "מורשה", "היא", "לכל", "ישראל", "מששת", "ימי", "בראשית", "אמר", "רב", "חנא", "בר", "ביזנא", "אמר", "רבי", "שמעון", "חסידא", "כל", "המונע", "הלכה", "מפי", "תלמיד", "אפילו", "עוברין", "שבמעי", "אמו", "מקללין", "אותו", "שנאמר", "(משלי", "יא,", "כו)", "מונע", "בר"]

abbrev denied (heir taught : Bool) := heir && !taught

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  if p = «moses» then decide ((words.drop 21).take 1 = ["משה"]) else
  if p = «jacob» then decide ((words.drop 24).take 1 = ["יעקב"]) else
  false

theorem textualCase (taught : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «moses» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 25).take 4 = ["מורשה", "היא", "לכל", "ישראל"] ∧
     (words.drop 5).take 5 = ["כל", "המונע", "הלכה", "מפי", "תלמיד"]) ∧
    (denied true taught = true ↔ taught = false) := by
  refine ⟨by decide, ?_⟩
  cases taught <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «moses» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 10).take 4 = ["כאילו", "גוזלו", "מנחלת", "אבותיו"]) ∧
    ((denied a false = true ∧ denied b false = true) ↔ (a && b) = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TeachingAndInheritance
