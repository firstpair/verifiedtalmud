import VerifiedTalmud.Catalog
/-! 95a:18. The permission to enter conflicts with the exclusion recalled in the objection. The test requires both outcomes among two reported positions. Separate permissions accommodate both reports exactly when the positions differ. This paragraph alone is used without assigning the permission to either side. -/
namespace Talmud.EntryAfterTheCurtainIsRolledUp
open Catalog

def words : List String := ["ורמינהי", "הוגללו", "הפרוכת", "הותרו", "הזבין", "ומצורעין", "ליכנס", "לשם", "אמר", "רב", "אשי", "לא", "קשיא", "הא", "ר'", "אליעזר", "הא", "רבנן", "דתניא"]

abbrev reports1381 (first second : Bool) := (first || second) && !(first && second)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 9).take 2 = ["רב", "אשי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 14).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 7 = ["הוגללו", "הפרוכת", "הותרו", "הזבין", "ומצורעין", "ליכנס", "לשם"]) ∧
    (reports1381 p p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (e r : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 10 = ["אמר", "רב", "אשי", "לא", "קשיא", "הא", "ר'", "אליעזר", "הא", "רבנן"]) ∧
    (reports1381 e r = true ↔ e ≠ r) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases r <;> decide

end Talmud.EntryAfterTheCurtainIsRolledUp
