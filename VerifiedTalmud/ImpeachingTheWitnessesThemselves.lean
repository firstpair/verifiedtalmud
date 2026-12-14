import VerifiedTalmud.Catalog
/-! 5a:5–7. The first flag says the new testimony places the witnesses themselves elsewhere, the second that it only concerns the victim or the killer. Only testimony about the witnesses themselves makes them conspirators. The first flag selects Rabbi Yehuda’s view, the second says the set is the first one. He calls the impeaching pair a conspiracy and executes only the first set; the first tanna executes them all. -/
namespace Talmud.ImpeachingTheWitnessesThemselves
open Catalog

def paragraph5 : List String := ["מתני׳", "אין", "העדים", "נעשים", "זוממין", "עד", "שיזימו", "את", "עצמן"]
def paragraph6 : List String := ["כיצד", "אמרו", "מעידין", "אנו", "באיש", "פלוני", "שהרג", "את", "הנפש", "אמרו", "להם", "היאך", "אתם", "מעידין", "שהרי", "נהרג", "זה", "או", "ההורג", "זה", "היה", "עמנו", "אותו", "היום", "במקום", "פלוני", "אין", "אלו", "זוממין", "אבל", "אמרו", "להם", "היאך", "אתם", "מעידין", "שהרי", "אתם", "הייתם", "עמנו", "אותו", "היום", "במקום", "פלוני", "הרי", "אלו", "זוממין", "ונהרגין", "על", "פיהם"]
def paragraph7 : List String := ["באו", "אחרים", "והזימום", "באו", "אחרים", "והזימום", "אפי'", "מאה", "כולם", "יהרגו", "רבי", "יהודה", "אומר", "איסטטית", "היא", "זו", "ואינו", "נהרג", "אלא", "כת", "הראשונה", "בלבד:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev renderedZomemin (aboutWitnesses aboutEvent : Bool) := aboutWitnesses && !aboutEvent
abbrev executed (yehudaView firstSet : Bool) := firstSet || !yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 68).take 4 = ["רבי", "יהודה", "אומר", "איסטטית"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 45).take 5 = ["אתם", "הייתם", "עמנו", "אותו", "היום"]) ∧
    (renderedZomemin w false = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 71).take 8 = ["איסטטית", "היא", "זו", "ואינו", "נהרג", "אלא", "כת", "הראשונה"]) ∧
    (executed true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ImpeachingTheWitnessesThemselves
