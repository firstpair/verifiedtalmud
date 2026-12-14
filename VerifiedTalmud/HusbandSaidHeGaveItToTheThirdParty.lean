import VerifiedTalmud.Catalog
/-! 64a:16–17. The rule needs a husband who says “I divorced”; the second flag marks that statement, which he did not make. The agent died and the woman was not specified; the presumption that an agent performs his errand makes any woman possibly a relative of his wife. -/
namespace Talmud.HusbandSaidHeGaveItToTheThirdParty
open Catalog

def paragraph16 : List String := ["ולהימניה", "לבעל", "דאמר", "רב", "חייא", "בר", "אבין", "א\"ר", "יוחנן", "בעל", "שאמר", "גירשתי", "את", "אשתי", "נאמן", "מי", "קאמר", "גירשתי"]
def paragraph17 : List String := ["ולימא", "חזקה", "שליח", "עושה", "שליחותו", "דאמר", "רבי", "יצחק", "האומר", "לשלוחו", "צא", "וקדש", "לי", "אשה", "סתם", "ומת", "שלוחו", "אסור", "בכל", "הנשים", "שבעולם", "חזקה", "שליח", "עושה", "שליחותו"]

def words : List String := paragraph16 ++ paragraph17
abbrev believedHusband (isHusband saysIDivorced : Bool) := isHusband && saysIDivorced
abbrev forbiddenAllWomen (agentDied unspecified : Bool) := agentDied && unspecified

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 3).take 4 = ["רב", "חייא", "בר", "אבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 1 = ["יוחנן"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 23).take 3 = ["דאמר", "רבי", "יצחק"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 9).take 6 = ["בעל", "שאמר", "גירשתי", "את", "אשתי", "נאמן"]) ∧
    (believedHusband true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 33).take 6 = ["ומת", "שלוחו", "אסור", "בכל", "הנשים", "שבעולם"]) ∧
    (forbiddenAllWomen true u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.HusbandSaidHeGaveItToTheThirdParty
