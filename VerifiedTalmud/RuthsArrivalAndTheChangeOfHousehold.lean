import VerifiedTalmud.Catalog
/-! 91a:9. The death reported concerns the wife of the third person. She remains unnamed. Use two ordered instants in a single illustrative day of width eight. -/
namespace Talmud.RuthsArrivalAndTheChangeOfHousehold
open Catalog

def words : List String := ["וא\"ר", "יצחק", "אותו", "היום", "שבאת", "רות", "המואביה", "לארץ", "ישראל", "מתה", "אשתו", "של", "בעז", "והיינו", "דאמרי", "אינשי", "עד", "דלא", "שכיב", "שיכבא", "קיימא", "מנו", "בייתיה"]

abbrev report53 := («rabbi-yitzhak»,«ruth»,«boaz»)
abbrev day (tick width : Nat) := tick / width

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 1 = ["יצחק"]) else
  if p = «ruth» then decide ((words.drop 5).take 1 = ["רות"]) else
  if p = «boaz» then decide ((words.drop 12).take 1 = ["בעז"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «ruth» = true ∧
     inPassage «boaz» = true ∧
     (words.drop 0).take 13 = ["וא\"ר", "יצחק", "אותו", "היום", "שבאת", "רות", "המואביה", "לארץ", "ישראל", "מתה", "אשתו", "של", "בעז"]) ∧
    (report53.1 ≠ report53.2.1 ∧ report53.2.1 ≠ report53.2.2 ∧ report53.1 ≠ report53.2.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «ruth» = true ∧
     inPassage «boaz» = true ∧
     (words.drop 16).take 7 = ["עד", "דלא", "שכיב", "שיכבא", "קיימא", "מנו", "בייתיה"]) ∧
    (2 < 5 ∧ day 2 8 = day 5 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RuthsArrivalAndTheChangeOfHousehold
