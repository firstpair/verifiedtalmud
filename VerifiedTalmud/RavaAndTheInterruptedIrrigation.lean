import VerifiedTalmud.Catalog
/-! 77a:2–3. Rava separates an unexpected interruption from a customary one. Changing only whether the workers are local changes who bears the loss exactly when the river is known to stop. Taking the reported rain outcome as worker loss and the arrival of river water as employer loss, an interruption agrees with the latter rather than the former only when the interruption is usual and the workers are outsiders. -/
namespace Talmud.RavaAndTheInterruptedIrrigation
open Catalog

def paragraph2 : List String := ["ואמר", "רבא", "האי", "מאן", "דאוגיר", "אגורי", "לדוולא", "ואתא", "מטרא", "פסידא", "דפועלים", "אתא", "נהרא", "פסידא", "דבעל", "הבית", "ויהיב", "להו", "כפועל", "בטל"]
def paragraph3 : List String := ["ואמר", "רבא", "האי", "מאן", "דאוגיר", "אגורי", "לדוולא", "ופסק", "נהרא", "בפלגא", "דיומא", "אי", "לא", "עביד", "דפסיק", "פסידא", "דפועלים", "עביד", "דפסיק", "אי", "בני", "מתא", "פסידא", "דפועלים", "לאו", "בני", "מתא", "פסידא", "דבעל", "הבית"]

def words : List String := paragraph2 ++ paragraph3
def employerLoss (usual localWorker : Bool) := usual && !localWorker

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 27).take 4 = ["ופסק", "נהרא", "בפלגא", "דיומא"] ∧
     (words.drop 31).take 6 = ["אי", "לא", "עביד", "דפסיק", "פסידא", "דפועלים"] ∧
     (words.drop 39).take 5 = ["אי", "בני", "מתא", "פסידא", "דפועלים"] ∧
     (words.drop 44).take 6 = ["לאו", "בני", "מתא", "פסידא", "דבעל", "הבית"]) ∧
    (employerLoss u true ≠ employerLoss u false ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 4 = ["ואתא", "מטרא", "פסידא", "דפועלים"] ∧
     (words.drop 11).take 5 = ["אתא", "נהרא", "פסידא", "דבעל", "הבית"] ∧
     (words.drop 27).take 4 = ["ופסק", "נהרא", "בפלגא", "דיומא"]) ∧
    ((employerLoss u l = true ∧ employerLoss u l ≠ false) ↔ u = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases l <;> decide

end Talmud.RavaAndTheInterruptedIrrigation
