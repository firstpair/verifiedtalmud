import VerifiedTalmud.Catalog
/-! 106b:7–8. The first flag says the source case is lighter, the second that the inference is refuted. If punishment implies a warning, the warning for fat need not be stated; it could come a fortiori from a carcass. A carcass imparts impurity, which fat does not; the inference is refuted. -/
namespace Talmud.RavinaDerivesTheFatWarning
open Catalog

def paragraph7 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "א\"כ", "לא", "יאמר", "לאו", "בחלב", "ותיתי", "ק\"ו", "מנבילה", "מה", "נבילה", "שלא", "ענש", "הזהיר", "חלב.", "שענש", "אינו", "דין", "שהזהיר"]
def paragraph8 : List String := ["אתא", "לקמיה", "דרבא", "א\"ל", "מנבלה", "נמי", "לא", "אתיא", "דאיכא", "למיפרך", "מה", "לנבלה", "שכן", "מטמא"]

def words : List String := paragraph7 ++ paragraph8
abbrev derivable (sourceLighter refuted : Bool) : Bool := sourceLighter && !refuted

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["לרב", "אשי"]) else
  if p = «rava» then decide ((words.drop 24).take 1 = ["דרבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 4 = ["לא", "יאמר", "לאו", "בחלב"]) ∧
    (derivable true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 34).take 2 = ["שכן", "מטמא"]) ∧
    (derivable s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RavinaDerivesTheFatWarning
