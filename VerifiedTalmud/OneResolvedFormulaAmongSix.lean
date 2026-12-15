import VerifiedTalmud.Catalog
/-! 65b:13–14. Keep the six formulations separate, including instructions that may sound similar in translation. The overlap identifies the one instruction explicitly ruled ineffective here. Absence from that overlap leaves the other questions open. -/
namespace Talmud.OneResolvedFormulaAmongSix
open Catalog

def paragraph13 : List String := ["איבעיא", "להו", "הוציאוה", "מהו", "עזבוה", "מהו", "התירוה", "מהו", "הניחוה", "מהו", "הועילו", "לה", "מהו", "עשו", "לה", "כדת", "מהו"]
def paragraph14 : List String := ["פשוט", "מיהא", "חדא", "דתניא", "עשו", "לה", "כדת", "עשו", "לה", "כנימוס", "עשו", "לה", "כראוי", "לא", "אמר", "כלום:"]

def words : List String := paragraph13 ++ paragraph14
inductive Formula where | remove | abandon | unbind | leave | help | byLaw | byCustom | proper deriving DecidableEq
open Formula
abbrev asked : List Formula := [remove,abandon,unbind,leave,help,byLaw]
abbrev rejected : List Formula := [byLaw,byCustom,proper]

theorem textualCase  :
    ((words.drop 2).take 15 = ["הוציאוה", "מהו", "עזבוה", "מהו", "התירוה", "מהו", "הניחוה", "מהו", "הועילו", "לה", "מהו", "עשו", "לה", "כדת", "מהו"]) ∧
    (asked.length = 6 ∧ asked.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Formula) :
    ((words.drop 17).take 3 = ["פשוט", "מיהא", "חדא"] ∧
     (words.drop 21).take 12 = ["עשו", "לה", "כדת", "עשו", "לה", "כנימוס", "עשו", "לה", "כראוי", "לא", "אמר", "כלום:"]) ∧
    ((f ∈ asked ∧ f ∈ rejected) ↔ f = byLaw) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.OneResolvedFormulaAmongSix
