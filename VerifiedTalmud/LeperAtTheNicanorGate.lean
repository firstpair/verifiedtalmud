import VerifiedTalmud.Catalog
/-! 33a:4–5. It follows Rabbi Yosei son of Rabbi Yehuda, who requires the north side to be distant; on his view (first flag) the offering cannot be slaughtered at the gate. “All this in writing from the hand of the Lord”: the plan is fixed in writing, so an added opening (second flag) is not allowed. -/
namespace Talmud.LeperAtTheNicanorGate
open Catalog

def paragraph4 : List String := ["אמר", "רב", "יוסף", "הא", "מני", "ר'", "יוסי", "ברבי", "יהודה", "היא", "דאמר", "מרחק", "צפון"]
def paragraph5 : List String := ["וליעבד", "פישפש", "אביי", "ורבא", "דאמרי", "תרוייהו", "(דברי", "הימים", "א", "כח,", "יט)", "הכל", "בכתב", "מיד", "ה'", "עלי", "השכיל", "(את)", "כל", "מלאכת", "התבנית"]

def words : List String := paragraph4 ++ paragraph5
abbrev slaughterAtGate (yoseView atGate : Bool) := !(yoseView && atGate)
abbrev pishpashAllowed (writtenPlan extraOpening : Bool) := !(writtenPlan && extraOpening)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יוסף", "הא"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 6).take 3 = ["יוסי", "ברבי", "יהודה"]) else
  if p = «abaye» then decide ((words.drop 15).take 2 = ["אביי", "ורבא"]) else
  if p = «rava» then decide ((words.drop 16).take 2 = ["ורבא", "דאמרי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 2 = ["מרחק", "צפון"]) ∧
    (slaughterAtGate true g = !g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 2 = ["וליעבד", "פישפש"]) ∧
    (pishpashAllowed true o = !o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.LeperAtTheNicanorGate
