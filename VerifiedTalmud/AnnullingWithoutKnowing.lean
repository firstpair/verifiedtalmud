import VerifiedTalmud.Catalog
/-! 87b:4–5. Flags: he knew there is annulment, he knew this was a vow, and the view of Rabbi Meir. The flags record that he is blind and the view of Rabbi Meir, who includes him; Rabbi Yehuda excludes him. -/
namespace Talmud.AnnullingWithoutKnowing
open Catalog

def paragraph4 : List String := ["מתני׳", "יודע", "אני", "שיש", "נדרים", "אבל", "איני", "יודע", "שיש", "מפירין", "יפר", "יודע", "אני", "שיש", "מפירין", "אבל", "איני", "יודע", "שזה", "נדר", "ר'", "מאיר", "אומר", "לא", "יפר", "וחכמים", "אומרים", "יפר"]
def paragraph5 : List String := ["גמ׳", "ורמינהו", "(במדבר", "לה,", "כג)", "בלא", "ראות", "פרט", "לסומא", "דברי", "רבי", "יהודה", "רבי", "מאיר", "אומר", "לרבות", "את", "הסומא"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayAnnul (knewNullifiers knewThisIsVow meir : Bool) := !knewNullifiers || (!knewThisIsVow && !meir)
abbrev exiled (blind meir : Bool) := !blind || meir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 20).take 4 = ["ר'", "מאיר", "אומר", "לא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 37).take 4 = ["דברי", "רבי", "יהודה", "רבי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 8 = ["ר'", "מאיר", "אומר", "לא", "יפר", "וחכמים", "אומרים", "יפר"]) ∧
    (mayAnnul true false m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 33).take 7 = ["בלא", "ראות", "פרט", "לסומא", "דברי", "רבי", "יהודה"]) ∧
    (exiled true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AnnullingWithoutKnowing
