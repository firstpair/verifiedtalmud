import VerifiedTalmud.Catalog
/-! 6b:19–21. The baraita explains repetition of the lists by the shesua for animals and the ra’a for birds. This answers the challenge from the three repeated species. The reply about the camel gives priority to a further derivation when one is available. -/
namespace Talmud.RepeatedAnimalLists
open Catalog

def paragraph19 : List String := ["אלא", "מעתה", "שפן", "שפן", "ארנבת", "ארנבת", "חזיר", "חזיר", "להני", "הוא", "דאתו"]
def paragraph20 : List String := ["אלא", "לכדתניא", "למה", "נשנו", "בבהמה", "מפני", "השסועה", "ובעופות", "מפני", "הראה"]
def paragraph21 : List String := ["גמל", "גמל", "נמי", "להכי", "הוא", "דאתא", "כל", "היכא", "דאיכא", "למידרש", "דרשינן"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
inductive ListKind where
  | animals | birds
inductive Addition where
  | shesua | raa
  deriving DecidableEq
def newEntry : ListKind → Addition
  | .animals => .shesua
  | .birds => .raa
def relyOnListAlone (canDerive : Bool) := !canDerive

theorem textualCase  :
    ((words.drop 2).take 6 = ["שפן", "שפן", "ארנבת", "ארנבת", "חזיר", "חזיר"] ∧
     (words.drop 15).take 6 = ["בבהמה", "מפני", "השסועה", "ובעופות", "מפני", "הראה"]) ∧
    (newEntry .animals = .shesua ∧ newEntry .birds = .raa) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (possible : Bool) :
    ((words.drop 21).take 6 = ["גמל", "גמל", "נמי", "להכי", "הוא", "דאתא"] ∧
     (words.drop 27).take 5 = ["כל", "היכא", "דאיכא", "למידרש", "דרשינן"]) ∧
    (relyOnListAlone possible = true ↔ possible = false) := by
  refine ⟨by decide, ?_⟩
  cases possible <;> decide

end Talmud.RepeatedAnimalLists
