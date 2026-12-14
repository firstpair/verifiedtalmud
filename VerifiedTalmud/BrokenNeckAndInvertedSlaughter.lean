import VerifiedTalmud.Catalog
/-! 20b:5–7. The first flag says the neck bone is broken, the second that most of the flesh is broken with it. Ze’eiri rules such a creature a carcass; Rav Ḥisda brings support from pinching with a knife. The first flag says the knife is concealed (Rav Huna’s reason), the second that it presses (Rava’s). Either defect alone makes the pinching invalid. -/
namespace Talmud.BrokenNeckAndInvertedSlaughter
open Catalog

def paragraph5 : List String := ["אמר", "זעירי", "נשברה", "מפרקת", "ורוב", "בשר", "עמה", "נבלה"]
def paragraph6 : List String := ["אמר", "רב", "חסדא", "אף", "אנן", "נמי", "תנינא", "מלק", "בסכין", "מטמא", "בגדים", "אבית", "הבליעה", "ואי", "אמרת", "טרפה", "הויא", "מליקתה", "זו", "היא", "שחיטתה", "תהני", "לה", "סכין", "לטהרה", "מידי", "נבלה"]
def paragraph7 : List String := ["אמרי", "התם", "משום", "דלאו", "שחיטה", "היא", "כלל", "מאי", "טעמא", "רב", "הונא", "אמר", "מפני", "שהוא", "מחליד", "רבא", "אמר", "מפני", "שהוא", "דורס"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev neveilah (neckBroken mostFlesh : Bool) : Bool := neckBroken && mostFlesh
abbrev pinchValid (concealed pressed : Bool) : Bool := !concealed && !pressed

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 0).take 2 = ["אמר", "זעירי"]) else
  if p = «rav-chisda» then decide ((words.drop 9).take 2 = ["רב", "חסדא"]) else
  if p = «rav-huna» then decide ((words.drop 44).take 2 = ["רב", "הונא"]) else
  if p = «rava» then decide ((words.drop 50).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «zeiri» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 6 = ["נשברה", "מפרקת", "ורוב", "בשר", "עמה", "נבלה"]) ∧
    (neveilah true true = true ∧ neveilah true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p c : Bool) :
    (inPassage «zeiri» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rava» = true ∧
     (words.drop 44).take 11 = ["רב", "הונא", "אמר", "מפני", "שהוא", "מחליד", "רבא", "אמר", "מפני", "שהוא", "דורס"]) ∧
    (pinchValid true p = false ∧ pinchValid c true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.BrokenNeckAndInvertedSlaughter
