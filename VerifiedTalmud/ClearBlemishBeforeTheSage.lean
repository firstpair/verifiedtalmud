import VerifiedTalmud.Catalog
/-! 36b:9–11. Whether a priest or an Israelite brought it, the blemish is plain; the second flag marks a clear-cut blemish. An Israelite’s firstborn is examined only with a priest present, since he is suspected on the priest’s money; the flags mark the Israelite and whether he would eat consecrated meat outside. -/
namespace Talmud.ClearBlemishBeforeTheSage
open Catalog

def paragraph9 : List String := ["ההוא", "שרוע", "דאתא", "לקמיה", "דרב", "אשי", "אמר", "למאי", "ניחוש", "ליה", "אי", "כהן", "הוא", "אי", "ישראל", "הוא", "הרי", "בכור", "ומומו", "עמו"]
def paragraph10 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "ודלמא", "ישראל", "הוא", "ואמר", "רב", "יהודה", "אין", "רואין", "בכור", "ישראל", "אלא", "א\"כ", "כהן", "עמו"]
def paragraph11 : List String := ["א\"ל", "הכי", "השתא", "התם", "נהי", "דקדשים", "בחוץ", "לא", "אכיל", "אממוניה", "דכהן", "חשיד"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev mayExamine (priestPresent clearBlemish : Bool) := priestPresent || clearBlemish
abbrev suspectOnPriestsMoney (israelite eatsOutside : Bool) := israelite && !eatsOutside

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 4).take 3 = ["דרב", "אשי", "אמר"]) else
  if p = «ravina-(i)» then decide ((words.drop 21).take 2 = ["רבינא", "לרב"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 27).take 4 = ["ואמר", "רב", "יהודה", "אין"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 10).take 10 = ["אי", "כהן", "הוא", "אי", "ישראל", "הוא", "הרי", "בכור", "ומומו", "עמו"]) ∧
    (mayExamine p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 30).take 8 = ["אין", "רואין", "בכור", "ישראל", "אלא", "א\"כ", "כהן", "עמו"]) ∧
    (suspectOnPriestsMoney true false = true ∧ mayExamine p false = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ClearBlemishBeforeTheSage
