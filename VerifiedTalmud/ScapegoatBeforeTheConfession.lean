import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 113b:20–21. View 1 is that answer; view 2 is Rav Mani’s. After the lottery the goat still awaits the confession, so it is still fit to come to the entrance. Under view 2 only the confession matters, whatever the lottery. -/
namespace Talmud.ScapegoatBeforeTheConfession
open Catalog

def paragraph20 : List String := ["לא", "קשיא", "כאן", "קודם", "הגרלה", "כאן", "לאחר", "הגרלה", "אחר", "הגרלה", "נמי", "האיכא", "וידוי"]
def paragraph21 : List String := ["אלא", "אמר", "רב", "מני", "לא", "קשיא", "כאן", "קודם", "וידוי", "כאן", "לאחר", "וידוי:"]

def words : List String := paragraph20 ++ paragraph21
abbrev fitForEntrance (view : Nat) (afterLottery afterConfession : Bool) := if view = 1 then !afterLottery else !afterConfession

def inPassage (p : Person) : Bool :=
  if p = «rav-mani» then decide ((words.drop 15).take 2 = ["רב", "מני"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-mani» = true ∧
     (words.drop 8).take 5 = ["אחר", "הגרלה", "נמי", "האיכא", "וידוי"]) ∧
    (fitForEntrance 1 true c = false ∧ fitForEntrance 2 true false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-mani» = true ∧
     (words.drop 20).take 4 = ["קודם", "וידוי", "כאן", "לאחר"]) ∧
    (fitForEntrance 2 l true = false ∧ fitForEntrance 2 l false = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ScapegoatBeforeTheConfession
