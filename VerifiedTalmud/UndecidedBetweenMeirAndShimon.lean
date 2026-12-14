import VerifiedTalmud.Catalog
/-! 46b:10–11. The flags mark that Rabbi Meir and Rabbi Shimon are the disputants. Among the rules of decision none covers their dispute, so the question stands unresolved. ר"ש here is taken as Rabbi Shimon bar Yoḥai. The first flag marks Rav Mesharshiya’s view, the second that a rule of decision covers the case. Rav Mesharshiya says these rules are not to be relied on. -/
namespace Talmud.UndecidedBetweenMeirAndShimon
open Catalog

def paragraph10 : List String := ["איבעיא", "להו", "ר\"מ", "ור\"ש", "מאי", "תיקו"]
def paragraph11 : List String := ["אמר", "רב", "משרשיא", "ליתנהו", "להני", "כללי", "מנא", "ליה", "לרב", "משרשיא", "הא"]

def words : List String := paragraph10 ++ paragraph11
abbrev decided (meirSide shimonSide : Bool) := !(meirSide && shimonSide)
abbrev rulesApply (mesharshiyaView rule : Bool) := rule && !mesharshiyaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["ר\"מ"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 1 = ["ור\"ש"]) else
  if p = «rav-mesharshiya» then decide ((words.drop 7).take 2 = ["רב", "משרשיא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 0).take 2 = ["איבעיא", "להו"]) ∧
    (decided true true = false ∧ decided true false = true ∧ decided false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 9).take 3 = ["ליתנהו", "להני", "כללי"]) ∧
    (rulesApply false true = true ∧ rulesApply true r = false ∧ rulesApply m false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases m <;> decide

end Talmud.UndecidedBetweenMeirAndShimon
