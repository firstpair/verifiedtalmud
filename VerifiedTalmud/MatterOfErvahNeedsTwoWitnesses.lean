import VerifiedTalmud.Catalog
/-! 64a:14–15. Rabbi Yoḥanan rules that this is a matter of forbidden relations, which needs at least two witnesses; one is not enough. The flags mark that the document is still in his hand and that he could produce it. He is believed only if the bill could come out from under his hand; here it is lost. -/
namespace Talmud.MatterOfErvahNeedsTwoWitnesses
open Catalog

def paragraph14 : List String := ["בעל", "אמר", "לגירושין", "ושליש", "אומר", "לגירושין", "והיא", "אומרת", "נתן", "לי", "ואבד", "אמר", "רבי", "יוחנן", "הוה", "דבר", "שבערוה", "ואין", "דבר", "שבערוה", "פחות", "משנים"]
def paragraph15 : List String := ["ואמאי", "וליהימניה", "לשליש", "מי", "קא", "נפיק", "גיטא", "מתותי", "ידיה", "דלהימניה"]

def words : List String := paragraph14 ++ paragraph15
abbrev enough (ervah : Bool) (witnesses : Nat) : Bool := if ervah then decide (2 ≤ witnesses) else decide (1 ≤ witnesses)
abbrev agentTrusted (inHisHand couldProduce : Bool) : Bool := inHisHand && couldProduce

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 5 = ["ואין", "דבר", "שבערוה", "פחות", "משנים"]) ∧
    (enough true 1 = false ∧ enough true 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 6 = ["מי", "קא", "נפיק", "גיטא", "מתותי", "ידיה"]) ∧
    (agentTrusted h p = true ↔ h = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> decide

end Talmud.MatterOfErvahNeedsTwoWitnesses
