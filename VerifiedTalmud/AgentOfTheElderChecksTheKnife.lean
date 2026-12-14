import VerifiedTalmud.Catalog
/-! 18a:5–6. He examined the knife and found it intact. The first flag says the knife was examined, the second that it was intact. The elder who banned the slaughterer, Rava bar Ḥinnana in the English, is not identified in the catalog and is left unnamed. We are carrying out his agency: the elder asked them to examine the matter. The first flag says they acted as his agents, the second that he requested it. -/
namespace Talmud.AgentOfTheElderChecksTheKnife
open Catalog

def paragraph5 : List String := ["ההוא", "טבחא", "דלא", "סר", "סכינו", "קמיה", "דרבא", "בר", "חיננא", "שמתיה", "ועבריה", "ואכריז", "אבשריה", "דטרפה", "היא", "אקלעו", "מר", "זוטרא", "ורב", "אשי", "לגביה", "אמר", "להו", "ליעיינו", "רבה", "במלתיה", "דתלו", "ביה", "טפלי"]
def paragraph6 : List String := ["בדקה", "רב", "אשי", "לסכיניה", "ונמצאת", "יפה", "ואכשריה", "אמר", "ליה", "מר", "זוטרא", "ולא", "ליחוש", "מר", "לסבא", "א\"ל", "שליחותיה", "קא", "עבדינן"]

def words : List String := paragraph5 ++ paragraph6
abbrev fitMeat (knifeChecked intact : Bool) : Bool := knifeChecked && intact
abbrev noAffront (actingAsAgent requested : Bool) : Bool := actingAsAgent && requested

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 15).take 3 = ["אקלעו", "מר", "זוטרא"]) else
  if p = «rav-ashi» then decide ((words.drop 29).take 3 = ["בדקה", "רב", "אשי"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 29).take 7 = ["בדקה", "רב", "אשי", "לסכיניה", "ונמצאת", "יפה", "ואכשריה"]) ∧
    (fitMeat true true = true ∧ fitMeat k false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (a : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 45).take 3 = ["שליחותיה", "קא", "עבדינן"]) ∧
    (noAffront true true = true ∧ noAffront a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AgentOfTheElderChecksTheKnife
