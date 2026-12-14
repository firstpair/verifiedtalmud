import VerifiedTalmud.Catalog
/-! 54b:3–4. Compare satisfaction of the reported documentary condition with the tax condition for enjoyment of the land. The model distinguishes the two grounds without equating enjoyment with title. For a payer without a deed, only the special tax rule supplies the reported ground. -/
namespace Talmud.AbayeDuraTaxDistinction
open Catalog

def paragraph3 : List String := ["א\"ל", "אביי", "לרב", "יוסף", "מי", "אמר", "שמואל", "הכי", "והאמר", "שמואל", "דינא", "דמלכותא", "דינא", "ומלכא", "אמר", "לא", "ליקני", "ארעא", "אלא", "באיגרתא", "אמר", "ליה", "אנא", "לא", "ידענא", "עובדא", "הוה", "בדורא", "דרעותא", "בישראל", "דזבן", "ארעא", "מעובד", "כוכבי'", "ואתא", "ישראל", "אחרינא", "רפיק", "בה", "פורתא", "אתא", "לקמיה", "דרב", "יהודה", "אוקמה", "בידא", "דשני"]
def paragraph4 : List String := ["אמר", "ליה", "דורא", "דרעותא", "קאמרת", "התם", "באגי", "מטמרי", "הוו", "דאינהו", "גופייהו", "לא", "הוו", "יהבי", "טסקא", "למלכא", "ומלכא", "אמר", "מאן", "דיהיב", "טסקא", "ליכול", "ארעא"]

def words : List String := paragraph3 ++ paragraph4
abbrev basis (taxLand paid deed : Bool) := if taxLand then paid else deed

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 1 = ["יוסף"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 43).take 1 = ["יהודה"]) else
  false

theorem textualCase (p d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 10).take 3 = ["דינא", "דמלכותא", "דינא"] ∧
     (words.drop 15).take 5 = ["לא", "ליקני", "ארעא", "אלא", "באיגרתא"] ∧
     (words.drop 65).take 5 = ["מאן", "דיהיב", "טסקא", "ליכול", "ארעא"]) ∧
    (basis true p d ≠ basis false p d ↔ p ≠ d) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

theorem consequence (t : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 49).take 3 = ["דורא", "דרעותא", "קאמרת"] ∧
     (words.drop 58).take 5 = ["לא", "הוו", "יהבי", "טסקא", "למלכא"]) ∧
    (basis t true false = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.AbayeDuraTaxDistinction
