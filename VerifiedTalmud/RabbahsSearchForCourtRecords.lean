import VerifiedTalmud.Catalog
/-! 20b:1. Rav Ḥisda directs Rabbah to prepare for Rav Huna’s question. The ordered roles are instructor, investigator and anticipated questioner. This models Rabbah’s proposed use of the court-record rule at this stage of the argument. -/
namespace Talmud.RabbahsSearchForCourtRecords
open Catalog

def words : List String := ["חיישינן", "לשני", "שוירי", "א\"ל", "רב", "חסדא", "לרבה", "פוק", "עיין", "דלאורתא", "בעי", "לה", "רב", "הונא", "מינך", "נפק", "דק", "ואשכח", "דתנן", "כל", "מעשה", "ב\"ד", "הרי", "זה", "יחזיר"]

abbrev inquiry := («rav-chisda», «rabbah-b-nachmani», «rav-huna»)
abbrev returnByRecord (courtRecord duplicatePlace : Bool) := courtRecord

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 4).take 2 = ["רב", "חסדא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 6).take 1 = ["לרבה"]) else
  if p = «rav-huna» then decide ((words.drop 12).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 7).take 8 = ["פוק", "עיין", "דלאורתא", "בעי", "לה", "רב", "הונא", "מינך"]) ∧
    (inquiry.2.1 = «rabbah-b-nachmani» ∧ inquiry.2.2 = «rav-huna») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 0).take 3 = ["חיישינן", "לשני", "שוירי"] ∧
     (words.drop 19).take 6 = ["כל", "מעשה", "ב\"ד", "הרי", "זה", "יחזיר"]) ∧
    (returnByRecord true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RabbahsSearchForCourtRecords
