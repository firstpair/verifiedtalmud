import VerifiedTalmud.Catalog
/-! 12a:1. Rav Yehuda says she should not; without an examination the husband has no cause to withdraw. The flags mark the examination and his anxiety. His heart troubles him and he withdraws, if he is anxious. -/
namespace Talmud.ExaminationThatWorriesTheHusband
open Catalog

def words : List String := ["בעא", "מיניה", "רבי", "זירא", "מרב", "יהודה", "אשה", "מהו", "שתבדוק", "עצמה", "לבעלה", "אמר", "ליה", "לא", "תבדוק", "ותבדוק", "ומה", "בכך", "אם", "כן", "לבו", "נוקפו", "ופורש"]

abbrev separates (examined anxious : Bool) := examined && anxious

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 3).take 2 = ["זירא", "מרב"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 3 = ["יהודה", "אשה", "מהו"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 5 = ["אשה", "מהו", "שתבדוק", "עצמה", "לבעלה"]) ∧
    (separates false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 20).take 3 = ["לבו", "נוקפו", "ופורש"]) ∧
    (separates true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ExaminationThatWorriesTheHusband
