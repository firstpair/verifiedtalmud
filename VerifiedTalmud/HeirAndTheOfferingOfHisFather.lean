import VerifiedTalmud.Catalog
/-! 93a:5–6. The flags mark that we follow Rabbi Yehuda and that the person is the heir. Then he does not, since “his offering” excludes his father’s. The flags mark that we follow the Rabbis and that the person is the heir. “If he shall substitute” includes the heir in substitution, and they learn leaning from it. -/
namespace Talmud.HeirAndTheOfferingOfHisFather
open Catalog

def paragraph5 : List String := ["מאי", "טעמא", "דר'", "יהודה", "קרבנו", "ולא", "קרבן", "אביו", "ויליף", "תחלת", "הקדש", "מסוף", "הקדש", "מה", "סוף", "הקדש", "יורש", "אינו", "סומך", "אף", "תחילת", "הקדש", "יורש", "אינו", "מימר"]
def paragraph6 : List String := ["ורבנן", "(ויקרא", "כז,", "י)", "המר", "ימיר", "לרבות", "את", "היורש", "ויליף", "סוף", "הקדש", "מתחילת", "הקדש", "מה", "תחלת", "הקדש", "יורש", "מימר", "אף", "סוף", "הקדש", "יורש", "סומך"]

def words : List String := paragraph5 ++ paragraph6
abbrev heirLeans (yehudaView isHeir : Bool) : Bool := !(yehudaView && isHeir)
abbrev heirSubstitutes (rabbisView isHeir : Bool) : Bool := rabbisView && isHeir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["יהודה", "קרבנו"]) else
  false

theorem textualCase (y h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 4 = ["קרבנו", "ולא", "קרבן", "אביו"]) ∧
    (heirLeans y h = false ↔ y = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases h <;> decide

theorem consequence (r h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 5 = ["המר", "ימיר", "לרבות", "את", "היורש"]) ∧
    (heirSubstitutes r h = true ↔ r = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases h <;> decide

end Talmud.HeirAndTheOfferingOfHisFather
