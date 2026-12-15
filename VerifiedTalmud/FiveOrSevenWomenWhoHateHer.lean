import VerifiedTalmud.Catalog
/-! 117a:13–17. The flag is Rabbi Yehuda’s view. The Rabbis count five women; Rabbi Yehuda adds the father’s wife and the daughter-in-law, giving seven. First flag: one woman hates the other; second: the verse “as water reflects face to face” applies. Hatred is returned, so each of the extra women is already included in the five. -/
namespace Talmud.FiveOrSevenWomenWhoHateHer
open Catalog

def paragraph13 : List String := ["והאנן", "תנן", "חוץ", "משבע", "נשים", "ההיא", "ר'", "יהודה", "היא", "דתנן", "רבי", "יהודה", "מוסיף", "אף", "אשת", "אב", "והכלה"]
def paragraph14 : List String := ["אמרו", "לו", "אשת", "אב", "הרי", "היא", "בכלל", "בת", "הבעל", "כלה", "הרי", "בכלל", "חמותה"]
def paragraph15 : List String := ["ור'", "יהודה", "בשלמא", "חמותה", "סניא", "לה", "לכלה", "דאמרה", "קאכלה", "לגירסני", "אלא", "כלה", "מאי", "טעמא", "סניא", "לחמותה", "בשלמא", "בת", "הבעל", "דסניא", "לאשת", "האב", "דאמרה", "קאכלה", "לגירסני", "דאם", "אלא", "אשת", "האב", "מאי", "טעמא", "סניא", "לבת", "הבעל"]
def paragraph16 : List String := ["אלא", "מאי", "מוסיף", "תרתי", "אלא", "כלה", "מ\"ט", "סניא", "לחמותה", "דמגלה", "לבנה", "כל", "דעבדה", "אשת", "אב", "נמי", "סניא", "לבת", "הבעל", "דמגלה", "לאביה", "כל", "דעבדה"]
def paragraph17 : List String := ["ורבנן", "(משלי", "כז,", "יט)", "כמים", "הפנים", "לפנים", "כן", "לב", "האדם", "לאדם", "ורבי", "יהודה", "ההיא", "בדברי", "תורה", "כתיב"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev disqualified (yehudaView : Bool) : Nat := if yehudaView then 7 else 5
abbrev hatredReturned (hates mirrored : Bool) : Bool := hates && mirrored

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 7 = ["רבי", "יהודה", "מוסיף", "אף", "אשת", "אב", "והכלה"]) ∧
    (disqualified false = 5 ∧ disqualified true = 7 ∧ disqualified true = disqualified false + 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 91).take 7 = ["כמים", "הפנים", "לפנים", "כן", "לב", "האדם", "לאדם"]) ∧
    (hatredReturned true true = true ∧ hatredReturned false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FiveOrSevenWomenWhoHateHer
