import VerifiedTalmud.Catalog
/-! 73b:13. Fix the later marriage without a renewed statement of the condition, as explained by the aligned edition. Compare whether the original paternal consent condition persists. Keep the parties and lack of paternal consent fixed, changing only whether the condition remains operative. This is the objection. -/
namespace Talmud.TheFathersConsentAndTheLaterMarriage
open Catalog

def words : List String := ["איתיביה", "הריני", "בועליך", "על", "מנת", "שירצה", "אבא", "אע\"פ", "שלא", "רצה", "האב", "מקודשת", "ר'", "שמעון", "בן", "יהודה", "אומר", "משום", "ר\"ש", "רצה", "האב", "מקודשת", "לא", "רצה", "האב", "אינה", "מקודשת", "והא", "הכא", "דכי", "טעות", "אשה", "אחת", "דמי", "ופליגי"]

abbrev effective (conditionPersists consent : Bool) := !conditionPersists || consent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-yehudah» then decide ((words.drop 13).take 3 = ["שמעון", "בן", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 18).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 9 = ["על", "מנת", "שירצה", "אבא", "אע\"פ", "שלא", "רצה", "האב", "מקודשת"] ∧
     (words.drop 13).take 14 = ["שמעון", "בן", "יהודה", "אומר", "משום", "ר\"ש", "רצה", "האב", "מקודשת", "לא", "רצה", "האב", "אינה", "מקודשת"]) ∧
    (effective true c ≠ effective false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 27).take 8 = ["והא", "הכא", "דכי", "טעות", "אשה", "אחת", "דמי", "ופליגי"]) ∧
    (effective false false = true ∧ effective true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFathersConsentAndTheLaterMarriage
