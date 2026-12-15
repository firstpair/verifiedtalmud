import VerifiedTalmud.Catalog
/-! 104a:16. In each example exactly one element is absent. Omitting recital preserves validity and omitting shoe removal defeats it. The first verdict is Elazar’s and the second Akiva’s. Filtering all three single omissions isolates their disagreement. -/
namespace Talmud.WhichOmissionDividesTheSages
open Catalog

def words : List String := ["מתני׳", "חלצה", "ורקקה", "אבל", "לא", "קראה", "חליצתה", "כשרה", "קראה", "ורקקה", "אבל", "לא", "חלצה", "חליצתה", "פסולה", "חלצה", "וקראה", "אבל", "לא", "רקקה", "רבי", "אלעזר", "אומר", "חליצתה", "פסולה", "ר\"ע", "אומר", "חליצתה", "כשרה"]

inductive Omitted where | recital | shoe | spitting deriving DecidableEq
abbrev valid (akiva : Bool) : Omitted → Bool | .recital => true | .shoe => false | .spitting => akiva

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 20).take 2 = ["רבי", "אלעזר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 25).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 7 = ["חלצה", "ורקקה", "אבל", "לא", "קראה", "חליצתה", "כשרה"] ∧
     (words.drop 8).take 7 = ["קראה", "ורקקה", "אבל", "לא", "חלצה", "חליצתה", "פסולה"]) ∧
    (valid a .recital = true ∧ valid a .shoe = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 5 = ["חלצה", "וקראה", "אבל", "לא", "רקקה"] ∧
     (words.drop 20).take 9 = ["רבי", "אלעזר", "אומר", "חליצתה", "פסולה", "ר\"ע", "אומר", "חליצתה", "כשרה"]) ∧
    ([Omitted.recital,.shoe,.spitting].filter (fun o => valid false o != valid true o) = [.spitting]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhichOmissionDividesTheSages
