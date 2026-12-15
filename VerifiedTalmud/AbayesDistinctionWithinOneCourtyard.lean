import VerifiedTalmud.Catalog
/-! 13a:14–15. In Abaye’s reading the permitted ordinary move is from a house into its own courtyard. Restrict the model to the destinations compared here. This clause concerns danger of loss. Only the stated move to another courtyard is represented. -/
namespace Talmud.AbayesDistinctionWithinOneCourtyard
open Catalog

def paragraph14 : List String := ["מתני׳", "אין", "מפנין", "מבית", "לבית", "אבל", "מפנה", "הוא", "לחצרו", "אין", "מביאין", "כלים", "מבית", "האומן", "אם", "חושש", "להם", "מפנן", "לחצר", "אחרת:"]
def paragraph15 : List String := ["גמ׳", "והאמרת", "רישא", "אין", "מפנין", "כלל", "אמר", "אביי", "סיפא", "אתאן", "לבית", "שבחצר:"]

def words : List String := paragraph14 ++ paragraph15
inductive Move where | betweenHouses | ownCourt | otherCourt deriving DecidableEq
abbrev ordinary (m : Move) := m = .ownCourt
abbrev rescue (risk : Bool) (m : Move) := risk = true ∧ m = .otherCourt

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 26).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 8 = ["אין", "מפנין", "מבית", "לבית", "אבל", "מפנה", "הוא", "לחצרו"] ∧
     (words.drop 28).take 4 = ["סיפא", "אתאן", "לבית", "שבחצר:"]) ∧
    (ordinary .ownCourt ∧ ¬ ordinary .betweenHouses ∧ ¬ ordinary .otherCourt) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 9).take 11 = ["אין", "מביאין", "כלים", "מבית", "האומן", "אם", "חושש", "להם", "מפנן", "לחצר", "אחרת:"]) ∧
    (rescue r .otherCourt ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AbayesDistinctionWithinOneCourtyard
