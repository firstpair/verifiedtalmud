import VerifiedTalmud.Catalog
/-! 144b:7–8. The flags mark a groomsman’s gift and a gift of kindness such as jugs of wine or oil. The groomsman’s gift is collectible in court; kindness is not. The flags mark a gift sent to the father and its being reciprocated. The mishna speaks of gifts sent to the father, which return to the common estate. -/
namespace Talmud.GroomsmansGiftsCollectedInCourt
open Catalog

def paragraph7 : List String := ["מתני׳", "האחין", "שעשו", "מקצתן", "שושבינות", "בחיי", "האב", "חזרה", "שושבינות", "חזרה", "לאמצע", "שהשושבינות", "נגבית", "בבית", "דין", "אבל", "השולח", "לחבירו", "כדי", "יין", "וכדי", "שמן", "אין", "נגבין", "בב\"ד", "מפני", "שהן", "גמילות", "חסדים:"]
def paragraph8 : List String := ["גמ׳", "ורמינהי", "שלח", "לו", "אביו", "שושבינות", "כשהיא", "חוזרת", "חוזרת", "לו", "נשתלחה", "לאביו", "שושבינות", "כשהיא", "חוזרת", "חוזרת", "מן", "האמצע", "אמר", "רבי", "אסי", "א\"ר", "יוחנן", "כי", "תנן", "נמי", "מתניתין", "נשתלחה", "לאביו", "תנן"]

def words : List String := paragraph7 ++ paragraph8
abbrev collectible (groomsmanGift kindness : Bool) : Bool := groomsmanGift && !kindness
abbrev toCommon (sentToFather : Bool) (reciprocated : Bool) : Bool := sentToFather && reciprocated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 47).take 3 = ["אמר", "רבי", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 51).take 2 = ["יוחנן", "כי"]) else
  false

theorem textualCase (g k : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 4 = ["שהשושבינות", "נגבית", "בבית", "דין"]) ∧
    (collectible g k = true ↔ g = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases k <;> decide

theorem consequence (f r : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 52).take 7 = ["כי", "תנן", "נמי", "מתניתין", "נשתלחה", "לאביו", "תנן"]) ∧
    (toCommon f r = true ↔ f = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases r <;> decide

end Talmud.GroomsmansGiftsCollectedInCourt
