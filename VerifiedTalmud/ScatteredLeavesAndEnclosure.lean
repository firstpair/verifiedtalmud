import VerifiedTalmud.Catalog
/-! 31a:4–5. The second flag records a vessel placed on them before the festival so that the wind does not scatter them. This follows the first proposed reading, on which Rabbi Yose drops the requirement of nearness. The passage offers it as a question. -/
namespace Talmud.ScatteredLeavesAndEnclosure
open Catalog

def paragraph4 : List String := ["אמר", "רבא", "עלי", "קנים", "ועלי", "גפנים", "אף", "על", "גב", "דמכנפי", "להו", "ומותבי", "כיון", "דאי", "מדלי", "זיקא", "מבדר", "להו", "כמפוזרים", "דמו", "ואסורין", "ואי", "אתנח", "מנא", "מאתמול", "עלייהו", "שפיר", "דמי:"]
def paragraph5 : List String := ["איזהו", "קרפף", "וכו':", "אבעיא", "להו", "היכי", "קאמר", "כל", "שסמוך", "לעיר", "והוא", "דאית", "ליה", "פותחת", "ואתא", "ר'", "יוסי", "למימר", "כיון", "דאית", "ליה", "פותחת", "אפילו", "בתוך", "תחום", "שבת", "נמי"]

def words : List String := paragraph4 ++ paragraph5
abbrev permitted (gathered weighted : Bool) := gathered && weighted
abbrev firstView (near lock : Bool) := near && lock
abbrev yoseView (_near lock : Bool) := lock

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 44).take 1 = ["יוסי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 3 = ["כמפוזרים", "דמו", "ואסורין"] ∧
     (words.drop 21).take 7 = ["ואי", "אתנח", "מנא", "מאתמול", "עלייהו", "שפיר", "דמי:"]) ∧
    (permitted true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (n l : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 35).take 7 = ["כל", "שסמוך", "לעיר", "והוא", "דאית", "ליה", "פותחת"] ∧
     (words.drop 50).take 5 = ["אפילו", "בתוך", "תחום", "שבת", "נמי"]) ∧
    (firstView n l ≠ yoseView n l ↔ n = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases l <;> decide

end Talmud.ScatteredLeavesAndEnclosure
