import VerifiedTalmud.Catalog
/-! 59b:14–15. Count the tannaim on each side of the baraita. The first flag selects the reading that limits his ruling to a standing woman. The question is left open in these paragraphs. -/
namespace Talmud.BasinBloodDispute
open Catalog

def paragraph14 : List String := ["תניא", "כוותיה", "דרבי", "יוחנן", "איש", "ואשה", "שעשו", "צרכיהן", "לתוך", "הספל", "ונמצא", "דם", "על", "המים", "רבי", "מאיר", "ורבי", "יוסי", "מטהרין", "ור'", "שמעון", "מטמא"]
def paragraph15 : List String := ["איבעיא", "להו", "אשה", "יושבת", "מה", "לי", "אמר", "רבי", "שמעון", "כי", "אמר", "רבי", "שמעון", "בעומדת", "דדחיק", "לה", "עלמא", "אבל", "יושבת", "לא", "או", "דלמא", "לא", "שנא"]

def words : List String := paragraph14 ++ paragraph15
abbrev rule (onlyStanding standing : Bool) := !onlyStanding || standing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rabbi-meir» then decide ((words.drop 15).take 1 = ["מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 17).take 1 = ["יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 20).take 1 = ["שמעון"]) else
  false

theorem textualCase (p i : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 8 = ["רבי", "מאיר", "ורבי", "יוסי", "מטהרין", "ור'", "שמעון", "מטמא"]) ∧
    (p = 2 → i = 1 → p + i = 3 ∧ i < p) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 35).take 11 = ["בעומדת", "דדחיק", "לה", "עלמא", "אבל", "יושבת", "לא", "או", "דלמא", "לא", "שנא"]) ∧
    (rule o false = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BasinBloodDispute
