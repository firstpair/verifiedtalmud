import VerifiedTalmud.Catalog
/-! 119b:12, 119b:29. In vertical order only the upper grains rely on those beneath. In the tightly packed row the dependence is mutual. The accompanying example of wheat in the days of Shimon ben Shetaḥ addresses the further size objection separately. Follow the alternative version across the page to the mishna on combining. Reish Lakish admits bone as protection. Rabbi Yoḥanan includes hair too. Compare only bone and hair and leave the earlier dispute over handles separate. -/
namespace Talmud.RowOfWheatAndAccountOfTheHair
open Catalog

def paragraph12 : List String := ["בשלמא", "עיליתא", "צריכי", "לתתיתא", "אלא", "תתיתא", "מאי", "צריכי", "לעיליתא", "בחד", "דרא"]
def paragraph29 : List String := ["ואיכא", "דמתני", "לה"]
def context119bp13 : List String := ["ומי", "איכא", "כביצה", "אוכלין", "בחד", "דרא", "בחטי", "דשמעון", "בן", "שטח"]
def context120ap2 : List String := ["אמר", "ריש", "לקיש", "לא", "שנו", "אלא", "עצם", "דהוי", "שומר", "אבל", "נימא", "לא", "הויא", "שומר", "ור'", "יוחנן", "אמר", "אפילו", "נימא", "נמי", "הויא", "שומר"]
def context120ap1 : List String := ["אמתניתין", "העור", "והרוטב", "והקיפה", "וכו'", "מצטרפין", "לטמא", "טומאת", "אוכלין"]
def words : List String := paragraph12 ++ paragraph29

def needs (tight upper : Bool) := upper || tight
def shields (includesHair hair : Bool) := !hair || includesHair

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-shetach» then decide ((context119bp13.drop 6).take 4 = ["בחטי", "דשמעון", "בן", "שטח"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context120ap2.drop 0).take 3 = ["אמר", "ריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context120ap2.drop 14).take 3 = ["ור'", "יוחנן", "אמר"]) else
  false

theorem neighbors (t : Bool) :
    (inPassage «shimon-b-shetach» = true ∧
     (words.drop 5).take 6 = ["תתיתא", "מאי", "צריכי", "לעיליתא", "בחד", "דרא"]) ∧
    ((needs t false = needs t true ↔ t = true) ∧ needs t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem recension (h : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context120ap1.drop 5).take 4 = ["מצטרפין", "לטמא", "טומאת", "אוכלין"] ∧
     (words.drop 11).take 3 = ["ואיכא", "דמתני", "לה"]) ∧
    ((shields false h ≠ shields true h ↔ h = true) ∧ shields true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.RowOfWheatAndAccountOfTheHair
