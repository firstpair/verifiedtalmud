import VerifiedTalmud.Catalog
/-! 51a:22. The flags mark that the party knew of the condition and forgave it. Rabbi Yehuda spoke only of one who knew and waived. Without knowledge there is no waiver, so Rabbi Yehuda’s case does not reach Rav’s. -/
namespace Talmud.RavOnKnowingAndWaiving
open Catalog

def words : List String := ["אמר", "לך", "רב", "אנא", "דאמרי", "אפי'", "לר'", "יהודה", "עד", "כאן", "לא", "קאמר", "ר'", "יהודה", "התם", "אלא", "דידעה", "וקא", "מחלה"]

abbrev waived (knew forgave : Bool) := knew && forgave

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "לך", "רב"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 2 = ["לר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 3 = ["דידעה", "וקא", "מחלה"]) ∧
    (waived true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 5 = ["אנא", "דאמרי", "אפי'", "לר'", "יהודה"]) ∧
    (waived false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RavOnKnowingAndWaiving
