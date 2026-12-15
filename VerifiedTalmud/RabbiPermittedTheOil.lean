import VerifiedTalmud.Catalog
/-! 35b:9–10. Items 0, 1 and 2 are milk milked by a gentile unobserved, bread and oil. All were forbidden; Rabbi (Rabbi Yehuda HaNasi) and his court permitted the oil. The first flag marks eating, the second an item on the list. The listed items are forbidden to eat, but benefit from them is not forbidden. -/
namespace Talmud.RabbiPermittedTheOil
open Catalog

def paragraph9 : List String := ["מתני׳", "ואלו", "דברים", "של", "עובדי", "כוכבים", "אסורין", "ואין", "איסורן", "איסור", "הנאה", "חלב", "שחלבו", "עובד", "כוכבים", "ואין", "ישראל", "רואהו", "והפת", "והשמן", "שלהן", "רבי", "ובית", "דינו", "התירו", "השמן"]
def paragraph10 : List String := ["והשלקות", "וכבשין", "שדרכן", "לתת", "לתוכן", "יין", "וחומץ", "וטרית", "טרופה", "וציר", "שאין", "בה", "דגה", "כלבית", "שוטטת", "בו", "והחילק", "וקורט", "של", "חלתית", "ומלח", "שלקונדית", "הרי", "אלו", "אסורין", "ואין", "איסורן", "איסור", "הנאה:"]

def words : List String := paragraph9 ++ paragraph10
abbrev forbidden (item : Nat) (afterRabbi : Bool) : Bool := !(decide (item = 2) && afterRabbi)
abbrev prohibitedUse (eating listed : Bool) : Bool := listed && eating

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 21).take 3 = ["רבי", "ובית", "דינו"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 21).take 5 = ["רבי", "ובית", "דינו", "התירו", "השמן"]) ∧
    (forbidden 2 true = false ∧ forbidden 2 false = true ∧ forbidden 1 true = true ∧ forbidden 0 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 48).take 7 = ["הרי", "אלו", "אסורין", "ואין", "איסורן", "איסור", "הנאה:"]) ∧
    (prohibitedUse true true = true ∧ prohibitedUse false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RabbiPermittedTheOil
