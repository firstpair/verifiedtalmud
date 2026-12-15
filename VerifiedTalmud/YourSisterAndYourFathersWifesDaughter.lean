import VerifiedTalmud.Catalog
/-! 22b:13–14. The first flag says she is his father’s daughter, the second his mother’s; the Rabbis need the verse for the sister who is both, to show no warning is drawn from an inference. The flag says the woman counts only as the daughter of his father’s wife. He is liable for “your sister”, not as daughter of his father’s wife. -/
namespace Talmud.YourSisterAndYourFathersWifesDaughter
open Catalog

def paragraph13 : List String := ["ורבנן", "האי", "אחותך", "היא", "מאי", "עבדי", "ליה", "מיבעי", "להו", "לחייבו", "על", "אחותו", "בת", "אביו", "ובת", "אמו", "לומר", "שאין", "מזהירין", "מן", "הדין"]
def paragraph14 : List String := ["ורבי", "יוסי", "בר'", "יהודה", "אם", "כן", "לכתוב", "רחמנא", "אחותך", "היא", "למה", "לי", "משום", "אחותך", "אתה", "מחייבו", "ואי", "אתה", "מחייבו", "משום", "בת", "אשת", "אביו"]

def words : List String := paragraph13 ++ paragraph14
abbrev liableAsSister (p : Person) (fathersWifesDaughter : Bool) : Bool := if p = «rabbi-yose-b-yehudah» then !fathersWifesDaughter else true
abbrev bothParents (fathersDaughter mothersDaughter : Bool) : Bool := fathersDaughter && mothersDaughter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 21).take 4 = ["ורבי", "יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 9).take 7 = ["לחייבו", "על", "אחותו", "בת", "אביו", "ובת", "אמו"]) ∧
    (bothParents a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 33).take 11 = ["משום", "אחותך", "אתה", "מחייבו", "ואי", "אתה", "מחייבו", "משום", "בת", "אשת", "אביו"]) ∧
    (liableAsSister «rabbi-yose-b-yehudah» b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.YourSisterAndYourFathersWifesDaughter
