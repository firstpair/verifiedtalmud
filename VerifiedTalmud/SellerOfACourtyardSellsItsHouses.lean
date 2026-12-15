import VerifiedTalmud.Catalog
/-! 67a:2–3. Item 0 is houses, pits and caves, item 1 a shop; the first flag marks Rabbi Eliezer’s view, the second a shop that opens into the courtyard. The houses and pits pass, but not movables. The flags are as before. Shops that open into it pass with it; Rabbi Eliezer, ben Hyrcanus, says only the open space of the courtyard is sold. -/
namespace Talmud.SellerOfACourtyardSellsItsHouses
open Catalog

def paragraph2 : List String := ["מתני׳", "המוכר", "את", "החצר", "מכר", "בתים", "בורות", "שיחין", "ומערות", "אבל", "לא", "את", "המטלטלין", "בזמן", "שאמר", "לו", "הוא", "וכל", "מה", "שבתוכו", "הרי", "כולן", "מכורין", "בין", "כך", "ובין", "כך", "לא", "מכר", "לא", "את", "המרחץ", "ולא", "את", "בית", "הבד", "שבתוכה", "רבי", "אליעזר", "אומר", "המוכר", "את", "החצר", "לא", "מכר", "אלא", "אוירה", "של", "חצר:"]
def paragraph3 : List String := ["גמ׳", "תנו", "רבנן", "המוכר", "את", "החצר", "מכר", "בתים", "החיצונים", "ובתים", "הפנימים", "ובית", "החולסאות", "חנויות", "פתוחות", "לתוכה", "נמכרות", "עמה", "ושאין", "פתוחות", "לתוכה", "אין", "נמכרות", "עמה", "פתוחות", "לכאן", "ולכאן", "[אלו]", "ואלו", "נמכרות", "עמה", "ר\"א", "אומר", "המוכר", "את", "החצר", "לא", "מכר", "אלא", "מילוסא", "של", "חצר"]

def words : List String := paragraph2 ++ paragraph3
abbrev sold (eliezer opensInto : Bool) (item : Nat) : Bool := !eliezer && (item == 0 || (item == 1 && opensInto))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 37).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 5 = ["מכר", "בתים", "בורות", "שיחין", "ומערות"]) ∧
    (sold false o 0 = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 62).take 5 = ["חנויות", "פתוחות", "לתוכה", "נמכרות", "עמה"]) ∧
    (sold false o 1 = o ∧ sold true o 0 = false ∧ sold true o 1 = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SellerOfACourtyardSellsItsHouses
