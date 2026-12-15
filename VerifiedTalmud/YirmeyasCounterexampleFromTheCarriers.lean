import VerifiedTalmud.Catalog
/-! 52a:12–15. Yirmeya challenges the inference from the ordinary sequence of carriers. The night option is missing from the standard schedule but remains possible for the accompanying offerings. The ordinary list can be accurate without exhausting alternatives. Both deferred slots remain outside it. -/
namespace Talmud.YirmeyasCounterexampleFromTheCarriers
open Catalog

def paragraph12 : List String := ["אמרוה", "רבנן", "קמיה", "דרבי", "ירמיה", "אמר", "בבלאי", "טפשאי", "משום", "דיתבו", "באתרא", "דחשוכא", "אמרי", "שמעתתא", "דמחשכן"]
def paragraph13 : List String := ["אלא", "דקתני", "שביעי", "בסלת", "תשיעי", "ביין", "ה\"נ", "דלא", "בטלי"]
def paragraph14 : List String := ["(במדבר", "כט,", "יח)", "מנחתם", "ונסכיהם", "בלילה", "מנחתם", "ונסכיהם", "אפילו", "למחר"]
def paragraph15 : List String := ["אלא", "דאי", "לא", "קתני", "ה\"נ", "דאי", "לא", "קתני"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
inductive TimeSlot where | sameDay | night | nextDay deriving DecidableEq
abbrev typical := [TimeSlot.sameDay]
abbrev possible := typical ++ [.night,.nextDay]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 3).take 2 = ["דרבי", "ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 17).take 4 = ["שביעי", "בסלת", "תשיעי", "ביין"] ∧
     (words.drop 27).take 3 = ["מנחתם", "ונסכיהם", "בלילה"]) ∧
    (TimeSlot.night ∈ possible ∧ TimeSlot.night ∉ typical) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 30).take 4 = ["מנחתם", "ונסכיהם", "אפילו", "למחר"] ∧
     (words.drop 35).take 3 = ["דאי", "לא", "קתני"]) ∧
    (possible.filter (fun t => !(typical.contains t)) = [.night,.nextDay]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YirmeyasCounterexampleFromTheCarriers
