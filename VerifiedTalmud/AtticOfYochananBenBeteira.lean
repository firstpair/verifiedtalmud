import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 41b:16–17. The flags mark that the item is ritual fringes and that it is a lulav. The elders of Beit Shammai and Beit Hillel ruled that fringes have no measure, and likewise a lulav; anything else is outside the ruling. The flags mark that there is no maximum length and that there is no minimum length. The Gemara answers “No”: the ruling removes only the upper bound, so a reading in which a minimum remains is not “no measure at all”. -/
namespace Talmud.AtticOfYochananBenBeteira
open Catalog

def paragraph16 : List String := ["למימרא", "דאית", "להו", "שיעורא", "ורמינהו", "ציצית", "אין", "ציצית", "אלא", "יוצא", "ואין", "ציצית", "אלא", "משהו", "וכבר", "עלו", "זקני", "ב\"ש", "וזקני", "ב\"ה", "לעליית", "יוחנן", "בן", "בתירא", "ואמרו", "ציצית", "אין", "לה", "שיעור", "כיוצא", "בו", "לולב", "אין", "בו", "שיעור"]
def paragraph17 : List String := ["מאי", "לאו", "אין", "לה", "שיעור", "כלל", "לא"]

def words : List String := paragraph16 ++ paragraph17
abbrev hasNoMeasure (isTzitzit isLulav : Bool) : Bool := isTzitzit || isLulav
abbrev noMeasureAtAll (noMaximum noMinimum : Bool) : Bool := noMaximum && noMinimum

def inPassage (p : Person) : Bool :=
  if p = «yochanan-b-beteira» then decide ((words.drop 21).take 3 = ["יוחנן", "בן", "בתירא"]) else
  false

theorem textualCase (t l : Bool) :
    (inPassage «yochanan-b-beteira» = true ∧
     (words.drop 20).take 4 = ["לעליית", "יוחנן", "בן", "בתירא"]) ∧
    (hasNoMeasure t l = false ↔ t = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases l <;> decide

theorem consequence (x : Bool) :
    (inPassage «yochanan-b-beteira» = true ∧
     (words.drop 35).take 7 = ["מאי", "לאו", "אין", "לה", "שיעור", "כלל", "לא"]) ∧
    (noMeasureAtAll x false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.AtticOfYochananBenBeteira
