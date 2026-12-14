import VerifiedTalmud.Catalog
/-! 111b:2–3. Number the three names from zero in the order given. Record only identifications stated without an alternative. For Shimon the paragraph offers two candidates. The model therefore leaves that position open. -/
namespace Talmud.ThreeNamesIdentified
open Catalog

def paragraph2 : List String := ["וכן", "אמרו", "יצחק", "ושמעון", "ואושעיא", "אמרו", "דבר", "אחד", "הלכה", "כר'", "יהודה", "בפרדות", "דתניא", "רבי", "יהודה", "אומר", "פרדה", "שתבעה", "אין", "מרביעין", "עליה", "לא", "סוס", "ולא", "חמור", "אלא", "מינה"]
def paragraph3 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "יצחק", "זה", "רבי", "יצחק", "נפחא", "שמעון", "זה", "ר\"ש", "בן", "פזי", "ואמרי", "לה", "ר\"ל", "אושעיא", "זה", "רבי", "אושעיא", "ברבי"]

def words : List String := paragraph2 ++ paragraph3
abbrev identified (n : Nat) : Option Person := if n = 0 then some «rabbi-yitzhak-nappaha» else if n = 2 then some «rabbi-oshaya» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 29).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 35).take 2 = ["יצחק", "נפחא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 47).take 3 = ["רבי", "אושעיא", "ברבי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 0).take 8 = ["וכן", "אמרו", "יצחק", "ושמעון", "ואושעיא", "אמרו", "דבר", "אחד"]) ∧
    (identified 0 = some «rabbi-yitzhak-nappaha» ∧ identified 2 = some «rabbi-oshaya») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 32).take 5 = ["יצחק", "זה", "רבי", "יצחק", "נפחא"]) ∧
    (identified 1 = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeNamesIdentified
