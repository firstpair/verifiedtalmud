import VerifiedTalmud.Catalog
/-! 2:4:3. Why mention “on condition”, when the ruling holds even without it? The first flag says the words were stated, the second that the base rule holds; the ruling follows the base rule either way. It is needed: even when he says “on condition”, one might think the case differs. The first flag says he said it, the second that the case could be thought to differ. Plain Jerusalem Talmud רבי אבין is not identified with a catalog entry, so he is left unnamed. -/
namespace Talmud.OnConditionStillNeeded
open Catalog

def words : List String := ["לָמָּה", "לִי", "עַל", "מְנָת", "אֲפִילוּ", "שֶׁלֹּא", "עַל", "מְנָת.", "רִבִּי", "אָבִין", "בְּשֵׁם", "רִבִּי", "שַׁמַּיי", "לָכֵן", "צְרִיכָה", "אֲפִילוּ", "אָמַר", "לוֹ", "עַל", "מְנָת."]

abbrev holds (onCondition baseRule : Bool) : Bool := baseRule
abbrev needsSaying (saidOnCondition couldDiffer : Bool) : Bool := saidOnCondition && couldDiffer

def inPassage (p : Person) : Bool :=
  if p = «rebbi-shammai» then decide ((words.drop 10).take 3 = ["בְּשֵׁם", "רִבִּי", "שַׁמַּיי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rebbi-shammai» = true ∧
     (words.drop 0).take 8 = ["לָמָּה", "לִי", "עַל", "מְנָת", "אֲפִילוּ", "שֶׁלֹּא", "עַל", "מְנָת."]) ∧
    (holds c true = true ∧ holds c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «rebbi-shammai» = true ∧
     (words.drop 13).take 6 = ["לָכֵן", "צְרִיכָה", "אֲפִילוּ", "אָמַר", "לוֹ", "עַל"]) ∧
    (needsSaying true true = true ∧ needsSaying s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OnConditionStillNeeded
