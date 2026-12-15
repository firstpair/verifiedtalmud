import VerifiedTalmud.Catalog
/-! 77a:3. The local response cites Psalms. The western response invokes the question about Sarah in Genesis. Preserve the anonymous regional report alongside the alternate personal attribution. -/
namespace Talmud.TwoVersesForTheHospitalityQuestion
open Catalog

def words : List String := ["מכל", "מקום", "קשיא", "הכא", "תרגמו", "(תהלים", "מה,", "יד)", "כל", "כבודה", "בת", "מלך", "פנימה", "במערבא", "אמרי", "ואיתימא", "ר'", "יצחק", "אמר", "קרא", "(בראשית", "יח,", "ט)", "ויאמרו", "אליו", "איה", "שרה", "אשתך", "וגו'"]

inductive Source where | psalm | genesis deriving DecidableEq
abbrev citation (west : Bool) : Source := if west then .genesis else .psalm
abbrev namedSpeaker (west alternate : Bool) := if west && alternate then some «rabbi-yitzhak» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 16).take 2 = ["ר'", "יצחק"]) else
  if p = «sarah» then decide ((words.drop 26).take 1 = ["שרה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «sarah» = true ∧
     (words.drop 3).take 2 = ["הכא", "תרגמו"] ∧
     (words.drop 8).take 5 = ["כל", "כבודה", "בת", "מלך", "פנימה"] ∧
     (words.drop 13).take 2 = ["במערבא", "אמרי"] ∧
     (words.drop 25).take 3 = ["איה", "שרה", "אשתך"]) ∧
    (citation false = .psalm ∧ citation true = .genesis) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «sarah» = true ∧
     (words.drop 13).take 7 = ["במערבא", "אמרי", "ואיתימא", "ר'", "יצחק", "אמר", "קרא"] ∧
     (words.drop 25).take 3 = ["איה", "שרה", "אשתך"]) ∧
    (citation true = .genesis ∧ (namedSpeaker true a = some «rabbi-yitzhak» ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoVersesForTheHospitalityQuestion
