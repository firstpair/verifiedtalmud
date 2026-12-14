import VerifiedTalmud.Catalog
/-! 9a:11–12. The first flag marks space within the opening and the second an area of four by four. Rav Ḥanin bar Rava, who reports it, has no catalog entry. A true flag marks an alley that opens to a karmelit. -/
namespace Talmud.PostInsideTheOpening
open Catalog

def paragraph11 : List String := ["וכי", "תימא", "דאית", "ביה", "ד'", "על", "ד'", "והאמר", "רב", "חנין", "בר", "רבא", "אמר", "רב", "תוך", "הפתח", "אע\"פ", "שאין", "בו", "ד'", "על", "ד'", "צריך", "לחי", "אחר", "להתירו"]
def paragraph12 : List String := ["ורבא", "התם", "דפתוח", "לכרמלית"]

def words : List String := paragraph11 ++ paragraph12
abbrev needsPost (inOpening _fourByFour : Bool) := inOpening
abbrev distinguished (karmelit : Bool) := karmelit

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 12).take 3 = ["אמר", "רב", "תוך"]) else
  if p = «rava» then decide ((words.drop 26).take 1 = ["ורבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 4 = ["צריך", "לחי", "אחר", "להתירו"]) ∧
    (needsPost true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 27).take 3 = ["התם", "דפתוח", "לכרמלית"]) ∧
    (distinguished k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.PostInsideTheOpening
