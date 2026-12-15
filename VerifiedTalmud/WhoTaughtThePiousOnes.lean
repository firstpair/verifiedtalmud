import VerifiedTalmud.Catalog
/-! 69a:10. It is Rabban Shimon ben Gamliel (written רשב"ג; taken to be the Tanna rabban-shimon-b-gamliel-(ii) of the mishna), so the anonymous ruling is an individual’s. The flags mark an individual’s view and an anonymous mishna. Rabbi Yoḥanan, in a parenthetical clause, is left unnamed. He rules like an anonymous mishna, not like an individual’s ruling cited by name; without anonymity there is nothing to follow. -/
namespace Talmud.WhoTaughtThePiousOnes
open Catalog

def words : List String := ["וכי", "תימא", "מאן", "תנא", "צנועין", "רשב\"ג", "(ורבי", "יוחנן", "כסתם", "יחידאה", "לא", "אמר)"]

abbrev followsStam (individual anonymous : Bool) : Bool := anonymous && !individual

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 4).take 2 = ["צנועין", "רשב\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 6 = ["וכי", "תימא", "מאן", "תנא", "צנועין", "רשב\"ג"]) ∧
    (followsStam true true = false ∧ followsStam false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 2).take 3 = ["מאן", "תנא", "צנועין"]) ∧
    (followsStam i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.WhoTaughtThePiousOnes
