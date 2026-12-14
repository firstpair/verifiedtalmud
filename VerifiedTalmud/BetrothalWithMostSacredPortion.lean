import VerifiedTalmud.Catalog
/-! 52b:15–16. A father may accept for his daughter or an agent for the woman, and she may even push in; any one suffices. Rabbi Yehuda reads “for all your needs”, the first flag; Rabbi Yose compares the portion to the fire, for eating only. -/
namespace Talmud.BetrothalWithMostSacredPortion
open Catalog

def paragraph15 : List String := ["אמר", "ר'", "יוסי", "יאמרו", "מאיר", "שכב", "יהודה", "כעס", "יוסי", "שתק", "דברי", "תורה", "מה", "תהא", "עליה", "וכי", "אין", "אדם", "עשוי", "לקבל", "קידושין", "לבתו", "בעזרה", "ואין", "אשה", "עשויה", "לעשות", "לה", "שליח", "לקבל", "קידושיה", "בעזרה", "ועוד", "דחקה", "ונכנסה", "מאי"]
def paragraph16 : List String := ["תניא", "ר'", "יהודה", "אומר", "מקודשת", "ר'", "יוסי", "אומר", "אינה", "מקודשת", "אמר", "ר'", "יוחנן", "שניהם", "מקרא", "אחד", "דרשו", "(במדבר", "יח,", "ט)", "וזה", "יהיה", "לך", "מקדש", "הקדשים", "מן", "האש", "ר'", "יהודה", "סבר", "לך", "ולכל", "צרכיך", "ור'", "יוסי", "סבר", "כאש", "מה", "אש", "לאכילה", "אף", "הוא", "נמי", "לאכילה"]

def words : List String := paragraph15 ++ paragraph16
abbrev questionRelevant (fatherAccepts agentAccepts womanEnters : Bool) := fatherAccepts || agentAccepts || womanEnters
abbrev validBetrothal (forAllNeeds usedForBetrothal : Bool) := forAllNeeds && usedForBetrothal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 8).take 2 = ["יוסי", "שתק"]) else
  if p = «rabbi-meir» then decide ((words.drop 4).take 2 = ["מאיר", "שכב"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 2 = ["יהודה", "כעס"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 48).take 2 = ["יוחנן", "שניהם"]) else
  false

theorem textualCase (f a w : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 8 = ["וכי", "אין", "אדם", "עשוי", "לקבל", "קידושין", "לבתו", "בעזרה"]) ∧
    (questionRelevant true a w = true ∧ questionRelevant f true w = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases a <;> cases w <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 73).take 7 = ["מה", "אש", "לאכילה", "אף", "הוא", "נמי", "לאכילה"]) ∧
    (validBetrothal false u = false ∧ validBetrothal true u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.BetrothalWithMostSacredPortion
