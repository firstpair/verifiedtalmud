import VerifiedTalmud.Catalog
/-! 40a:13–15. The flag records that atonement was made. The first formulation makes completion follow atonement in both directions. Taken as two-way conditions they coincide. Their difference lies in which act is treated as the measure of the other, which the Gemara goes on to apply. -/
namespace Talmud.AtonedAndFinished
open Catalog

def paragraph13 : List String := ["מתקיף", "לה", "רב", "פפא", "ומי", "מצית", "אמרת", "הכי", "והתניא", "(ויקרא", "טז,", "כ)", "וכלה", "מכפר", "את", "הקודש", "אם", "כיפר", "כילה", "ואם", "לא", "כיפר", "לא", "כילה", "דברי", "ר\"ע"]
def paragraph14 : List String := ["א\"ל", "רבי", "יהודה", "מפני", "מה", "לא", "נאמר", "אם", "כילה", "כיפר", "ואם", "לא", "כילה", "לא", "כיפר"]
def paragraph15 : List String := ["אמר", "רב", "פפא", "לא", "נצרכא", "אלא", "לאת", "דם", "ובטבילה", "את", "אמר", "רב", "אחא", "בר", "יעקב", "לא", "נצרכא", "להכשיר"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev finished (atoned : Bool) := atoned

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 3).take 1 = ["פפא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 27).take 2 = ["רבי", "יהודה"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 53).take 3 = ["אחא", "בר", "יעקב"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 16).take 8 = ["אם", "כיפר", "כילה", "ואם", "לא", "כיפר", "לא", "כילה"]) ∧
    (finished a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 33).take 8 = ["אם", "כילה", "כיפר", "ואם", "לא", "כילה", "לא", "כיפר"]) ∧
    ((a = true ↔ f = true) ↔ (f = true ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases f <;> decide

end Talmud.AtonedAndFinished
