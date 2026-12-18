import VerifiedTalmud.Catalog
/-! 22a:9. Assign each occurrence the sense Daniel explains. Count the repeated Mene twice in the inscription and once in the list of meanings. Tekel concerns weighing and deficiency. Parsin concerns division and transfer of the kingdom. -/
namespace Talmud.DanielAndTheRepeatedWordOnTheWall
open Catalog

def words : List String := ["מאי", "פריש", "להו", "(דניאל", "ה,", "כה)", "מנא", "מנא", "תקל", "ופרסין", "מנא", "מנא", "אלהא", "מלכותך", "(והשלמת", "לך)", "תקיל", "תקילתא", "במאזניא", "והשתכחת", "חסיר", "(פרסין)", "פריסת", "מלכותך", "ויהיבת", "למדי", "ופרס"]

inductive Sense1588 where | numbered | weighed | divided deriving DecidableEq
abbrev reading1588 : List Sense1588 := [.numbered,.numbered,.weighed,.divided]

def inPassage (p : Person) : Bool :=
  if p = «daniel» then decide ((words.drop 3).take 1 = ["(דניאל"]) else
  false

theorem textualCase  :
    (inPassage «daniel» = true ∧
     (words.drop 6).take 4 = ["מנא", "מנא", "תקל", "ופרסין"]) ∧
    (reading1588.length = 4 ∧ reading1588.eraseDups.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «daniel» = true ∧
     (words.drop 16).take 11 = ["תקיל", "תקילתא", "במאזניא", "והשתכחת", "חסיר", "(פרסין)", "פריסת", "מלכותך", "ויהיבת", "למדי", "ופרס"]) ∧
    (reading1588.drop 2 = [.weighed,.divided]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DanielAndTheRepeatedWordOnTheWall
