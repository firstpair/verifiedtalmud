import VerifiedTalmud.Catalog
/-! 32b:2–3. The flags mark the wording “acquire” rather than “take” and that the agent carries a gift. With “take” the sender may retract, for a gift as for a bill of divorce. The flags mark that the husband said “it is void” and that he said only “void”. The first voids the bill; the second remains unresolved (none). -/
namespace Talmud.GiftAgentLikeDivorceAgent
open Catalog

def paragraph2 : List String := ["אמר", "אביי", "נקיטינן", "שליח", "מתנה", "הרי", "הוא", "כשליח", "הגט", "נפקא", "מינה", "להולך", "לאו", "כזכי", "דמי"]
def paragraph3 : List String := ["רבינא", "אשכחיה", "לרב", "נחמן", "בר", "יצחק", "דתלי", "וקאי", "בעיברא", "דדשא", "וקא", "מיבעיא", "ליה", "בטל", "מהו", "תיקו"]

def words : List String := paragraph2 ++ paragraph3
abbrev canRetract (zekhiWording isGift : Bool) : Bool := !zekhiWording
abbrev voidStatus (saidItIsVoid saidVoid : Bool) : Option Bool := if saidItIsVoid then some true else if saidVoid then none else some false

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "נקיטינן"]) else
  if p = «ravina-(i)» then decide ((words.drop 15).take 3 = ["רבינא", "אשכחיה", "לרב"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 17).take 4 = ["לרב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (z g : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 11).take 4 = ["להולך", "לאו", "כזכי", "דמי"]) ∧
    (canRetract false g = true ∧ canRetract true g = false ∧ canRetract z true = canRetract z false) := by
  refine ⟨by decide, ?_⟩
  cases z <;> cases g <;> decide

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 28).take 3 = ["בטל", "מהו", "תיקו"]) ∧
    (voidStatus false true = none ∧ voidStatus true b = some true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.GiftAgentLikeDivorceAgent
