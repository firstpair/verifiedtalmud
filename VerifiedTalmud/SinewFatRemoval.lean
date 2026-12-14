import VerifiedTalmud.Catalog
/-! 74b:4. A true flag denotes the thorough removal of the first view, whose author appears only in abbreviation here. Rabbi Yehuda trims level with the thigh. The model contrasts only thorough and level trimming. -/
namespace Talmud.SinewFatRemoval
open Catalog

def words : List String := ["אלא", "חלבו", "דגיד", "מפלג", "פליגי", "דתניא", "גיד", "הנשה", "מחטט", "אחריו", "בכל", "מקום", "שהוא", "וחותך", "שמנו", "מעיקרו", "דברי", "ר\"מ", "רבי", "יהודה", "אומר", "גוממו", "עם", "השופי"]

abbrev searches (thorough : Bool) := thorough

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 10 = ["גיד", "הנשה", "מחטט", "אחריו", "בכל", "מקום", "שהוא", "וחותך", "שמנו", "מעיקרו"]) ∧
    (searches true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 3 = ["גוממו", "עם", "השופי"]) ∧
    (searches a ≠ searches b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SinewFatRemoval
