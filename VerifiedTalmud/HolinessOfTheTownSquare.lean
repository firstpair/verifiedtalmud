import VerifiedTalmud.Catalog
/-! 26a:4–5. The square has no sanctity; prayer there on fasts is only occasional. The people pray in the square on fast days and at the ma’amadot, so on his view it is holy when so used. -/
namespace Talmud.HolinessOfTheTownSquare
open Catalog

def paragraph4 : List String := ["גמ׳", "בני", "העיר", "שמכרו", "רחובה", "של", "עיר", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "זו", "דברי", "ר'", "מנחם", "בר", "יוסי", "סתומתאה", "אבל", "חכ\"א", "הרחוב", "אין", "בו", "משום", "קדושה"]
def paragraph5 : List String := ["ור'", "מנחם", "בר", "יוסי", "מאי", "טעמיה", "הואיל", "והעם", "מתפללין", "בו", "בתעניות", "ובמעמדות", "ורבנן", "ההוא", "אקראי", "בעלמא:"]

def words : List String := paragraph4 ++ paragraph5
abbrev squareHoly (menahemView usedOnFasts : Bool) := menahemView && usedOnFasts

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 8).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 1 = ["יוחנן"]) else
  if p = «rabbi-menahem-b-r-yose» then decide ((words.drop 18).take 3 = ["מנחם", "בר", "יוסי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-menahem-b-r-yose» = true ∧
     (words.drop 22).take 7 = ["אבל", "חכ\"א", "הרחוב", "אין", "בו", "משום", "קדושה"]) ∧
    (squareHoly false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-menahem-b-r-yose» = true ∧
     (words.drop 35).take 6 = ["הואיל", "והעם", "מתפללין", "בו", "בתעניות", "ובמעמדות"]) ∧
    (squareHoly true u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.HolinessOfTheTownSquare
