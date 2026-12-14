import VerifiedTalmud.Catalog
/-! 3a:11–12. A spirit of purity fits either a permission or a duty; the second flag marks the duty. No one may be permitted, let alone obliged, to bring a spirit of impurity upon himself; with an impure spirit only a non-duty is consistent. -/
namespace Talmud.SpiritOfPurityAndTheDutyToWarn
open Catalog

def paragraph11 : List String := ["רבנן", "אמרי", "רוח", "טומאה", "רב", "אשי", "אמר", "רוח", "טהרה"]
def paragraph12 : List String := ["ומסתברא", "כמאן", "דאמר", "רוח", "טהרה", "דתניא", "וקנא", "את", "אשתו", "רשות", "דברי", "ר'", "ישמעאל", "ר\"ע", "אומר", "חובה", "אי", "אמרת", "בשלמא", "רוח", "טהרה", "שפיר", "אלא", "אי", "אמרת", "רוח", "טומאה", "רשות", "וחובה", "לעיולי", "לאיניש", "רוח", "טומאה", "בנפשיה"]

def words : List String := paragraph11 ++ paragraph12
abbrev consistentWithDuty (spiritPure isDuty : Bool) := spiritPure || !isDuty

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 4).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 21).take 1 = ["ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 22).take 2 = ["ר\"ע", "אומר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 5 = ["רב", "אשי", "אמר", "רוח", "טהרה"]) ∧
    (consistentWithDuty true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 36).take 7 = ["רשות", "וחובה", "לעיולי", "לאיניש", "רוח", "טומאה", "בנפשיה"]) ∧
    (consistentWithDuty false d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SpiritOfPurityAndTheDutyToWarn
