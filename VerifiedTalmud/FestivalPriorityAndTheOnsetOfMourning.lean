import VerifiedTalmud.Catalog
/-! 14b:8–9. Distinguish a preexisting observance from one beginning during the Festival. Hold the individual duty otherwise applicable. Model the priority of communal rejoicing over the individual observance during the Festival alone. -/
namespace Talmud.FestivalPriorityAndTheOnsetOfMourning
open Catalog

def paragraph8 : List String := ["אבל", "אינו", "נוהג", "אבילותו", "ברגל", "שנאמר", "(דברים", "טז,", "יד)", "ושמחת", "בחגך"]
def paragraph9 : List String := ["אי", "אבילות", "דמעיקרא", "הוא", "אתי", "עשה", "דרבים", "ודחי", "עשה", "דיחיד", "ואי", "אבילות", "דהשתא", "הוא", "לא", "אתי", "עשה", "דיחיד", "ודחי", "עשה", "דרבים"]

def words : List String := paragraph8 ++ paragraph9
abbrev displaced (already festival : Bool) := already && festival
abbrev prevented (already festival : Bool) := !already && festival

theorem textualCase (a f : Bool) :
    ((words.drop 11).take 10 = ["אי", "אבילות", "דמעיקרא", "הוא", "אתי", "עשה", "דרבים", "ודחי", "עשה", "דיחיד"] ∧
     (words.drop 21).take 11 = ["ואי", "אבילות", "דהשתא", "הוא", "לא", "אתי", "עשה", "דיחיד", "ודחי", "עשה", "דרבים"]) ∧
    (¬ (displaced a f = true ∧ prevented a f = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases f <;> decide

theorem consequence (a f : Bool) :
    ((words.drop 0).take 5 = ["אבל", "אינו", "נוהג", "אבילותו", "ברגל"] ∧
     (words.drop 16).take 5 = ["עשה", "דרבים", "ודחי", "עשה", "דיחיד"]) ∧
    ((displaced a f || prevented a f) = f) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases f <;> decide

end Talmud.FestivalPriorityAndTheOnsetOfMourning
