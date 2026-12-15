import VerifiedTalmud.Catalog
/-! 20b:13–15. The flags mark Rava’s reading (witnesses of delivery) and the tattoo reading. The mishna fits Rava; for Rami bar Ḥama it fits once it is read as a tattoo, so either reading suffices. The flags mark that the property is a flock and that it is held for the presumptive period. Flocks have no presumption of ownership; other property held for the period does. -/
namespace Talmud.FlocksHaveNoPresumption
open Catalog

def paragraph13 : List String := ["בשלמא", "מתני'", "לרבא", "לא", "קשיא", "בעדי", "מסירה", "ורבי", "אלעזר", "היא", "אלא", "לרמי", "בר", "חמא", "קשיא"]
def paragraph14 : List String := ["לרמי", "בר", "חמא", "נמי", "לא", "קשיא", "בכתובת", "קעקע", "השתא", "דאתית", "להכי", "מתניתין", "(לרבא)", "נמי", "לא", "תיקשי", "בכתובת", "קעקע"]
def paragraph15 : List String := ["מאי", "הוי", "עלה", "תא", "שמע", "דאמר", "ריש", "לקיש", "הגודרות", "אין", "להן", "חזקה"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev mishnaFits (ravaReading tattooReading : Bool) : Bool := ravaReading || tattooReading
abbrev hasPresumption (isFlock occupied : Bool) : Bool := !isFlock && occupied

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["לרבא"]) else
  if p = «rami-b-hama» then decide ((words.drop 11).take 3 = ["לרמי", "בר", "חמא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 39).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 8 = ["לרמי", "בר", "חמא", "נמי", "לא", "קשיא", "בכתובת", "קעקע"]) ∧
    (mishnaFits r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (f o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 41).take 4 = ["הגודרות", "אין", "להן", "חזקה"]) ∧
    (hasPresumption f o = true ↔ f = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

end Talmud.FlocksHaveNoPresumption
