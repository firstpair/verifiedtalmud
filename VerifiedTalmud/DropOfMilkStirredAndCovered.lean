import VerifiedTalmud.Catalog
/-! 108b:9–11. The first flag marks Rabbi Yehuda’s view, the second milk enough to flavour the gravy, spices and pieces. For him the piece itself becomes forbidden once it tastes of the milk; the Rabbis wait for flavour in everything. Rabbi Yehuda’s view holds where one neither stirred nor covered the pot; the Rabbis’ view where one stirred and covered. -/
namespace Talmud.DropOfMilkStirredAndCovered
open Catalog

def paragraph9 : List String := ["ואפשר", "לסוחטו", "עצמו", "תנאי", "היא", "דתניא", "טפת", "חלב", "שנפלה", "על", "החתיכה", "כיון", "שנתנה", "טעם", "בחתיכה", "החתיכה", "עצמה", "נעשת", "נבלה", "ואוסרת", "כל", "החתיכות", "כולן", "מפני", "שהן", "מינה", "דברי", "ר'", "יהודה"]
def paragraph10 : List String := ["וחכ\"א", "עד", "שתתן", "טעם", "ברוטב", "ובקיפה", "ובחתיכות"]
def paragraph11 : List String := ["אמר", "רבי", "נראין", "דברי", "ר'", "יהודה", "בשלא", "ניער", "ושלא", "כסה", "ודברי", "חכמים", "בשניער", "וכסה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev pieceForbidden (yehudaView flavorInAll : Bool) : Bool := yehudaView || flavorInAll
abbrev followsYehuda (stirred covered : Bool) : Bool := !stirred && !covered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 26).take 3 = ["דברי", "ר'", "יהודה"]) else
  if p = «rabi» then decide ((words.drop 36).take 2 = ["אמר", "רבי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 15).take 4 = ["החתיכה", "עצמה", "נעשת", "נבלה"]) ∧
    (pieceForbidden true f = true ∧ pieceForbidden false f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 38).take 8 = ["נראין", "דברי", "ר'", "יהודה", "בשלא", "ניער", "ושלא", "כסה"]) ∧
    (followsYehuda false false = true ∧ followsYehuda true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DropOfMilkStirredAndCovered
