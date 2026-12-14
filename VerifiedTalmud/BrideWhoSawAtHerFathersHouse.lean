import VerifiedTalmud.Catalog
/-! 68b:4–5. The first flag marks a woman who saw blood while still in her father’s house, the second that she is married. The rule refers to the case at the head of the chapter. The first flag marks pure days that interrupt her cycle, the second treating her as at the start of a new cycle. One might think so; the mishna teaches that she is not treated as new, so she is impure retroactively. -/
namespace Talmud.BrideWhoSawAtHerFathersHouse
open Catalog

def paragraph4 : List String := ["אמר", "לך", "רבא", "כי", "קתני", "מטמאה", "מעת", "לעת", "אריש", "פרקין", "קאי", "אראתה", "ועודה", "בבית", "אביה"]
def paragraph5 : List String := ["סד\"א", "כיון", "דמפסקי", "להו", "ימים", "טהורין", "כתחלת", "נדתה", "דמיא", "ולא", "תטמא", "מעת", "לעת", "קמ\"ל"]

def words : List String := paragraph4 ++ paragraph5
abbrev subject (atFathersHouse married : Bool) : Bool := atFathersHouse && !married
abbrev retroactive (interruptedByPureDays treatedAsNewCycle : Bool) : Bool := !(interruptedByPureDays && treatedAsNewCycle)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 3 = ["אריש", "פרקין", "קאי"]) ∧
    (subject true false = true ∧ subject false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 21).take 7 = ["כתחלת", "נדתה", "דמיא", "ולא", "תטמא", "מעת", "לעת"]) ∧
    (retroactive true false = true ∧ retroactive true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BrideWhoSawAtHerFathersHouse
