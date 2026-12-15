import VerifiedTalmud.Catalog
/-! 71a:16–17. Model the direction from an enclosed source to an outside recipient. The midwife’s direct contact in the mishna is a separate problem. Consider only the two barriers in Rabba’s comparison and assume otherwise effective contact. -/
namespace Talmud.RabbasTwoDirectionsOfEnclosure
open Catalog

def paragraph16 : List String := ["מתני׳", "האשה", "שמת", "ולדה", "בתוך", "מעיה", "ופשטה", "חיה", "את", "ידה", "ונגעה", "בו", "החיה", "טמאה", "טומאת", "שבעה", "והאשה", "טהורה", "עד", "שיצא", "הולד:"]
def paragraph17 : List String := ["גמ׳", "אמר", "רבה", "כשם", "שטומאה", "בלועה", "אינה", "מטמאה", "כך", "טהרה", "בלועה", "אינה", "מיטמאה"]

def words : List String := paragraph16 ++ paragraph17
abbrev transmits (sourceInside recipientInside : Bool) := !sourceInside && !recipientInside

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 22).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 16).take 5 = ["והאשה", "טהורה", "עד", "שיצא", "הולד:"] ∧
     (words.drop 24).take 5 = ["כשם", "שטומאה", "בלועה", "אינה", "מטמאה"]) ∧
    (transmits true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 29).take 5 = ["כך", "טהרה", "בלועה", "אינה", "מיטמאה"]) ∧
    (transmits s r = transmits r s ∧ transmits s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.RabbasTwoDirectionsOfEnclosure
