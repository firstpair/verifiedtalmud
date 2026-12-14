import VerifiedTalmud.Catalog
/-! 141b:4–5. The command to leave it is understood as applying from the outset, before the prohibition is violated. The command to burn it comes after the prohibition, so there are no lashes. Ravina is taken as the first of that name. -/
namespace Talmud.PositiveAfterProhibition
open Catalog

def paragraph4 : List String := ["דלמא", "התם", "היינו", "טעם", "דקסבר", "תעזוב", "מעיקרא", "משמע"]
def paragraph5 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "ת\"ש", "(שמות", "יב,", "י)", "לא", "תותירו", "ממנו", "עד", "בקר", "וגו'", "באש", "תשרופו", "בא", "הכתוב", "ליתן", "עשה", "אחר", "לא", "תעשה", "לומר", "לך", "שאין", "לוקין", "עליו", "דברי", "ר'", "יהודה"]

def words : List String := paragraph4 ++ paragraph5
abbrev lashes (linkedToPositive positiveComesFirst : Bool) := !linkedToPositive || positiveComesFirst

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 9).take 3 = ["רבינא", "לרב", "אשי"]) else
  if p = «rav-ashi» then decide ((words.drop 10).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 4).take 4 = ["דקסבר", "תעזוב", "מעיקרא", "משמע"]) ∧
    (lashes true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (t : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 24).take 12 = ["בא", "הכתוב", "ליתן", "עשה", "אחר", "לא", "תעשה", "לומר", "לך", "שאין", "לוקין", "עליו"]) ∧
    (lashes t false = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.PositiveAfterProhibition
