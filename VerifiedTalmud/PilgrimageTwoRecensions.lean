import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoVersionsOfThePaschalGroup
/-! 2a:7–8. For a person half enslaved and half free, model the initial reading as inclusion and Ravina’s later reading as exemption. In Beit Hillel’s initial schedule, day zero belongs to the master. Each pair of consecutive days splits the labor equally. The quotation ends as Beit Shammai begins to reply. -/
namespace Talmud.PilgrimageTwoRecensions
open Catalog

def paragraph7 : List String := ["ואיבעית", "אימא", "לעולם", "כדאמרי", "מעיקרא", "ודקא", "קשיא", "לך", "הא", "דרבינא", "לא", "קשיא", "כאן", "כמשנה", "ראשונה", "כאן", "כמשנה", "אחרונה", "דתנן", "מי", "שחציו", "עבד", "וחציו", "בן", "חורין", "עובד", "את", "רבו", "יום", "אחד", "ואת", "עצמו", "יום", "אחד", "דברי", "בית", "הלל"]
def paragraph8 : List String := ["אמרו", "להם", "בית", "שמאי"]

def words : List String := paragraph7 ++ paragraph8
def servesMaster (day : Nat) : Bool := decide (day % 2 = 0)
def appearanceRequired (later : Bool) : Bool := !later

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 8).take 2 = ["הא", "דרבינא"]) else
  false

abbrev parallelWords := (words.drop 10).take 27

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 12).take 6 = ["כאן", "כמשנה", "ראשונה", "כאן", "כמשנה", "אחרונה"] ∧
     parallelWords = ((Talmud.TwoVersionsOfThePaschalGroup.paragraph18).drop 0).take 27) ∧
    (appearanceRequired false = true ∧ appearanceRequired true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 25).take 12 = ["עובד", "את", "רבו", "יום", "אחד", "ואת", "עצמו", "יום", "אחד", "דברי", "בית", "הלל"] ∧
     (words.drop 37).take 4 = ["אמרו", "להם", "בית", "שמאי"]) ∧
    (servesMaster d ≠ servesMaster (d+1)) := by
  refine ⟨by decide, ?_⟩
  simp [servesMaster]
  omega

end Talmud.PilgrimageTwoRecensions
