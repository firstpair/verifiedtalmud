import VerifiedTalmud.Catalog
/-! 5a:18–19. Compare voluntary wine with wine associated with an obligation. Hold the nazirite status fixed. Count effective undertakings without specifying their duration. The second is counted in addition to the first. -/
namespace Talmud.MattanasAlternativeUsesOfTheNaziriteWords
open Catalog

def paragraph18 : List String := ["ורב", "מתנא", "נמי", "נילף", "מנזיר", "נזרו"]
def paragraph19 : List String := ["אמר", "לך", "ההוא", "לדרשה", "(במדבר", "ו,", "ג)", "מיין", "ושכר", "יזיר", "לאסור", "יין", "מצוה", "כיין", "רשות", "(במדבר", "ו,", "ב)", "כי", "יפליא", "לנדור", "נדר", "נזיר", "להזיר", "מלמד", "שהנזירות", "חלה", "על", "נזירות"]

def words : List String := paragraph18 ++ paragraph19
abbrev prohibited (obligatory includeDuty : Bool) := !obligatory || includeDuty
abbrev terms (already secondEffective : Bool) : Nat := already.toNat + secondEffective.toNat

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 0).take 2 = ["ורב", "מתנא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 0).take 6 = ["ורב", "מתנא", "נמי", "נילף", "מנזיר", "נזרו"] ∧
     (words.drop 16).take 5 = ["לאסור", "יין", "מצוה", "כיין", "רשות"]) ∧
    (prohibited d true ≠ prohibited d false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav-matenah» = true ∧
     (words.drop 28).take 7 = ["נזיר", "להזיר", "מלמד", "שהנזירות", "חלה", "על", "נזירות"]) ∧
    (terms true true = 2 ∧ terms true true = terms true false + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MattanasAlternativeUsesOfTheNaziriteWords
