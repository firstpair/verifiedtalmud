import VerifiedTalmud.Catalog
/-! 29a:11–12. Measure the emerged part and the whole in the same units. A strict majority exceeds what remains. The flags record emergence of the majority and emergence in the normal manner. -/
namespace Talmud.MajorityEmerged
open Catalog

def paragraph11 : List String := ["אמר", "רב", "פפא", "כתנאי", "יצא", "מחותך", "או", "מסורס", "משיצא", "רובו", "הרי", "הוא", "כילוד", "רבי", "יוסי", "אומר", "משיצא", "כתקנו", "מאי", "קאמר"]
def paragraph12 : List String := ["אמר", "רב", "פפא", "הכי", "קאמר", "יצא", "מחותך", "ומסורס", "משיצא", "רובו", "הרי", "הוא", "כילוד", "הא", "כתקנו", "הראש", "פוטר", "רבי", "יוסי", "אומר", "משיצא", "רובו", "כתקנו"]

def words : List String := paragraph11 ++ paragraph12
abbrev born (majority proper : Bool) := majority && proper

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 14).take 1 = ["יוסי"]) else
  false

theorem textualCase (out total : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 8).take 5 = ["משיצא", "רובו", "הרי", "הוא", "כילוד"]) ∧
    (total < 2*out → out ≤ total → total - out < out) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 37).take 6 = ["רבי", "יוסי", "אומר", "משיצא", "רובו", "כתקנו"]) ∧
    (born m p = true ↔ m = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

end Talmud.MajorityEmerged
