import VerifiedTalmud.Catalog
/-! 12a:10–12. The number is an hour of the day. For Rabbi Meir the witnesses’ testimony is stretched from the start of the first hour to the end of the fifth, but not into the night. Rabbi Yehuda allows a larger error, so the margin reaches the end of the sixth hour, one hour more than Rabbi Meir’s. -/
namespace Talmud.MarginOfErrorForWitnessesHours
open Catalog

def paragraph10 : List String := ["דיהבינן", "להו", "כולי", "טעותייהו", "לרבי", "מאיר", "יהבינן", "להו", "מתחילת", "שעה", "ראשונה", "עד", "סוף", "חמש"]
def paragraph11 : List String := ["ובדין", "הוא", "דניתיב", "להו", "מעיקרא", "טפי", "אלא", "בין", "יממא", "לליליא", "לא", "טעו", "אינשי"]
def paragraph12 : List String := ["ולרבי", "יהודה", "יהבינן", "להו", "מתחילת", "שעה", "ראשונה", "ועד", "סוף", "ששית", "ובדין", "הוא", "דניתיב", "להו", "מעיקרא", "טפי"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev lastHour (p : Person) : Nat := if p = «rabbi-meir» then 5 else if p = «rabbi-yehudah-b-ilai» then 6 else 0
abbrev withinMargin (p : Person) (h : Nat) : Bool := decide (1 ≤ h ∧ h ≤ lastHour p)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 2 = ["לרבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 27).take 2 = ["ולרבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 10 = ["לרבי", "מאיר", "יהבינן", "להו", "מתחילת", "שעה", "ראשונה", "עד", "סוף", "חמש"]) ∧
    (withinMargin «rabbi-meir» 5 = true ∧ withinMargin «rabbi-meir» 6 = false ∧ withinMargin «rabbi-meir» 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 10 = ["ולרבי", "יהודה", "יהבינן", "להו", "מתחילת", "שעה", "ראשונה", "ועד", "סוף", "ששית"]) ∧
    (lastHour «rabbi-yehudah-b-ilai» = lastHour «rabbi-meir» + 1 ∧ withinMargin «rabbi-yehudah-b-ilai» 6 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MarginOfErrorForWitnessesHours
