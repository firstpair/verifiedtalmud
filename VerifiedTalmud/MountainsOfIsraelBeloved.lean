import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 60b:14–15. Each nation built a great city and named it after a mountain of the Land of Israel; Hermon thus has three names. So that his brothers would not be called exiles; had only they been moved, they would be. The flags mark moving everyone and moving only the brothers. -/
namespace Talmud.MountainsOfIsraelBeloved
open Catalog

def paragraph14 : List String := ["(דברים", "ג,", "ט)", "צידונים", "יקראו", "לחרמון", "שריון", "תנא", "שניר", "ושריון", "מהרי", "ארץ", "ישראל", "מלמד", "שכל", "אחד", "ואחד", "מאומות", "העולם", "הלך", "ובנה", "לו", "כרך", "גדול", "לעצמו", "והעלה", "לו", "על", "שם", "הרי", "ארץ", "ישראל", "ללמדך", "שאפילו", "הרי", "ארץ", "ישראל", "חביבין", "על", "האומות", "העולם"]
def paragraph15 : List String := ["כיוצא", "בו", "(בראשית", "מז,", "כא)", "ואת", "העם", "העביר", "אותו", "לערים", "מאי", "נפקא", "מינה", "דלא", "ליקרו", "לאחיו", "גלוותא:"]

def words : List String := paragraph14 ++ paragraph15
abbrev hermonNames : List String := ["Hermon", "Sirion", "Senir"]
abbrev calledExiles (allMoved brothersOnly : Bool) : Bool := brothersOnly && !allMoved


def participant (p : Person) : Bool :=
  if p = «joseph» then decide ((paragraph15.drop 5).take 5 = ["ואת", "העם", "העביר", "אותו", "לערים"]) else
  false

theorem textualCase  :
    (participant «joseph» = true) ∧
    (((words.drop 8).take 5 = ["שניר", "ושריון", "מהרי", "ארץ", "ישראל"]) ∧
    (hermonNames.length = 3 ∧ hermonNames.head? = some "Hermon")) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (participant «joseph» = true) ∧
    (((words.drop 54).take 4 = ["דלא", "ליקרו", "לאחיו", "גלוותא:"]) ∧
    (calledExiles true b = false ∧ calledExiles false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MountainsOfIsraelBeloved
