import VerifiedTalmud.Catalog
/-! 116a:2. The second flag marks its use against the harm in the bitter herbs. Number lettuce 0, radish 1, leeks 2 and hot water 3. The speaker is written Rav Asi and is taken as Rabbi Ami’s colleague Rabbi Asi. -/
namespace Talmud.HarosetAndTheRemedies
open Catalog

def words : List String := ["אע\"פ", "שאין", "חרוסת", "מצוה:", "ואי", "לא", "מצוה", "משום", "מאי", "מייתי", "לה", "א\"ר", "אמי", "משום", "קפא", "אמר", "רב", "אסי", "קפא", "דחסא", "חמא", "קפא", "דחמא", "כרתי", "[קפא", "דכרתי", "חמימי]", "קפא", "דכולהו", "חמימי", "אדהכי", "והכי", "נימא", "הכי", "קפא", "קפא", "דכירנא", "לך", "ולשב", "בנתיך", "ולתמני", "כלתך:"]

abbrev brought (isCommandment remedy : Bool) := isCommandment || remedy
abbrev cure (plant : Nat) : Nat := if plant = 0 then 1 else if plant = 1 then 2 else 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 12).take 1 = ["אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 16).take 2 = ["רב", "אסי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 13).take 2 = ["משום", "קפא"]) ∧
    (brought false r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 18).take 6 = ["קפא", "דחסא", "חמא", "קפא", "דחמא", "כרתי"]) ∧
    (cure 0 = 1 ∧ cure 1 = 2 ∧ cure 2 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HarosetAndTheRemedies
