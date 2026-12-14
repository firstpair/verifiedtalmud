import VerifiedTalmud.Catalog
/-! 26a:14–15. The flag marks a consecrated animal. No one permits plucking it, so Rabbi Yannai’s dilemma concerns wool that came away by itself. The flag marks an offering brought for atonement. Those are not kept waiting, so wool does not grow on them; a firstborn and tithe animal, not for atonement, are kept. -/
namespace Talmud.WoolFromAnUnblemishedBurntOffering
open Catalog

def paragraph14 : List String := ["בעי", "ר'", "ינאי", "התולש", "צמר", "מעולה", "תמימה", "מהו", "תולש", "מי", "איכא", "מאן", "דשרי", "אלא", "צמר", "שנתלש", "מעולה", "תמימה", "מהו"]
def paragraph15 : List String := ["דחטאת", "ואשם", "לא", "תיבעי", "לך", "דכיון", "דלכפרה", "אתו", "לא", "משהו", "להו", "דבכור", "ומעשר", "נמי", "דכיון", "דלאו", "לכפרה", "אתו", "משהו", "להו", "כי", "תיבעי", "לך", "דעולה", "מאי", "כיון"]

def words : List String := paragraph14 ++ paragraph15
abbrev mayPluck (consecrated : Bool) := !consecrated
abbrev keptLong (forAtonement : Bool) := !forAtonement

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 1).take 2 = ["ר'", "ינאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 9).take 4 = ["מי", "איכא", "מאן", "דשרי"]) ∧
    (mayPluck true = false ∧ mayPluck false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 25).take 5 = ["דלכפרה", "אתו", "לא", "משהו", "להו"]) ∧
    (keptLong true = false ∧ keptLong false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WoolFromAnUnblemishedBurntOffering
