import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 96a:16–17. A true flag adopts the principle that an agent counts as the principal. The question concerns an agent lent together with the cow. The reply assigns the husband to one dispute and the agent to another. The model leaves the two rulings independent. -/
namespace Talmud.AgentAsOwnerQuestion
open Catalog

def paragraph16 : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "האומר", "לשלוחו", "צא", "והשאל", "לי", "עם", "פרתי", "מהו", "בעליו", "ממש", "בעינא", "וליכא", "או", "דלמא", "שלוחו", "של", "אדם", "כמותו", "ואיכא"]
def paragraph17 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרב", "אויא", "לרב", "אשי", "בעל", "פלוגתא", "דר'", "יוחנן", "ור\"ל", "שליח", "פלוגתא", "דר'", "יונתן", "ור'", "יאשיה"]

def words : List String := paragraph16 ++ paragraph17
abbrev ownerWith (agentCounts : Bool) := agentCounts
abbrev sameAnswer (husbandRule agentRule : Bool) := husbandRule == agentRule

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["לרב", "אשי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 1 = ["יוחנן"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 40).take 1 = ["יונתן"]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 42).take 1 = ["יאשיה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((paragraph16.drop 0).take 5 = ["אמר", "ליה", "רבינא", "לרב", "אשי"]) else
  if p = «rav-aha-b-rav-avya» then decide ((paragraph17.drop 1).take 5 = ["רב", "אחא", "בריה", "דרב", "אויא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((paragraph17.drop 12).take 1 = ["ור\"ל"]) else
  false

theorem textualCase (a : Bool) :
    (participant «ravina-(i)» = true ∧
     participant «rav-aha-b-rav-avya» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 13).take 4 = ["בעליו", "ממש", "בעינא", "וליכא"] ∧
     (words.drop 19).take 5 = ["שלוחו", "של", "אדם", "כמותו", "ואיכא"]) ∧
    (ownerWith a = true ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (participant «ravina-(i)» = true ∧
     participant «rav-aha-b-rav-avya» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 32).take 2 = ["בעל", "פלוגתא"] ∧
     (words.drop 37).take 2 = ["שליח", "פלוגתא"]) ∧
    (sameAnswer a b = true ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AgentAsOwnerQuestion
