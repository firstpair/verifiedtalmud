import VerifiedTalmud.Catalog
/-! 74a:20. The first flag selects Rebbi’s view, the second that the man said “on condition” rather than “from now”. For Rebbi “on condition” takes effect as from now. The baraita is Rebbi’s, and the Rabbis disagree with him; Rav Yehuda follows the Rabbis, for whom “on condition” takes effect only when the condition is met. -/
namespace Talmud.OnConditionMeansFromNow
open Catalog

def words : List String := ["אמר", "לך", "רב", "יהודה", "הא", "מני", "רבי", "היא", "דאמר", "רב", "הונא", "אמר", "רבי", "כל", "האומר", "על", "מנת", "כאומר", "מעכשיו", "דמי", "ופליגי", "רבנן", "עליה", "ואנא", "דאמרי", "כרבנן"]

abbrev fromNow (rebbiView onCondition : Bool) : Bool := !onCondition || rebbiView

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 4 = ["אמר", "לך", "רב", "יהודה"]) else
  if p = «rabi» then decide ((words.drop 5).take 3 = ["מני", "רבי", "היא"]) else
  if p = «rav-huna» then decide ((words.drop 8).take 5 = ["דאמר", "רב", "הונא", "אמר", "רבי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 13).take 7 = ["כל", "האומר", "על", "מנת", "כאומר", "מעכשיו", "דמי"]) ∧
    (fromNow true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 20).take 6 = ["ופליגי", "רבנן", "עליה", "ואנא", "דאמרי", "כרבנן"]) ∧
    (fromNow false c = !c ∧ (fromNow r c = false ↔ r = false ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.OnConditionMeansFromNow
