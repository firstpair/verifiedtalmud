import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 50b:5. The first flag marks that she came to disparage the court, the second that she described Shmuel mockingly. A mere appeal to Shmuel’s ruling incurs no ban. She described Shmuel as short, big-bellied, black and big-toothed, and he said that she had come to disgrace him; she was banned and died. -/
namespace Talmud.BannedForMockingShmuel
open Catalog

def words : List String := ["ההיא", "דאתיא", "לקמיה", "דרב", "יהודה", "מנהרדעא", "לדינא", "ואיתחייבת", "מן", "דינא", "אמרה", "ליה", "שמואל", "רבך", "הכי", "דנן", "אמר", "לה", "ידעת", "ליה", "אמרה", "ליה", "אין", "גוצא", "ורבה", "כריסיה", "אוכם", "ורבה", "שיניה", "אמר", "לה", "לבזוייה", "קאתית", "תיהוי", "ההיא", "אתתא", "בשמתא", "פקעה", "ומתה:"]

abbrev banned (cameToDisparage describedTeacher : Bool) := cameToDisparage && describedTeacher

def inPassage (p : Person) : Bool :=
  if p = «rav-yehuda-of-nehardea» then decide ((words.drop 3).take 3 = ["דרב", "יהודה", "מנהרדעא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 2 = ["שמואל", "רבך"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-yehuda-of-nehardea» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 4 = ["שמואל", "רבך", "הכי", "דנן"]) ∧
    (banned false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav-yehuda-of-nehardea» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 31).take 2 = ["לבזוייה", "קאתית"]) ∧
    (banned true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BannedForMockingShmuel
