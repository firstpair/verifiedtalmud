import VerifiedTalmud.Catalog
/-! 10b:11–13. The rule that there is no agency for a transgression applies when the agent is himself subject to liability (first flag); a courtyard is not, so when it is sent to take (second flag) the sender is liable. Ravina is taken as Ravina I. A woman and a slave are subject to liability (first flag true) though they cannot pay now, as they pay once divorced or freed; so the sender is not liable. -/
namespace Talmud.CourtyardSentToSteal
open Catalog

def paragraph11 : List String := ["אמר", "רבינא", "היכא", "אמרינן", "דאין", "שליח", "לדבר", "עבירה", "היכא", "דשליח", "בר", "חיובא", "הוא", "אבל", "בחצר", "דלאו", "בר", "חיובא", "הוא", "מיחייב", "שולחו"]
def paragraph12 : List String := ["אלא", "מעתה", "האומר", "לאשה", "ועבד", "צאו", "גנבו", "לי", "דלאו", "בני", "חיובא", "נינהו", "הכי", "נמי", "דמיחייב", "שולחן"]
def paragraph13 : List String := ["אמרת", "אשה", "ועבד", "בני", "חיובא", "נינהו", "והשתא", "מיהא", "לית", "להו", "לשלומי", "דתנן", "נתגרשה", "האשה", "נשתחרר", "העבד", "חייבין", "לשלם"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev senderLiable (agentCapable sentToSteal : Bool) := sentToSteal && !agentCapable

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["אמר", "רבינא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 13).take 8 = ["אבל", "בחצר", "דלאו", "בר", "חיובא", "הוא", "מיחייב", "שולחו"]) ∧
    (senderLiable false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 38).take 5 = ["אשה", "ועבד", "בני", "חיובא", "נינהו"]) ∧
    (senderLiable true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CourtyardSentToSteal
