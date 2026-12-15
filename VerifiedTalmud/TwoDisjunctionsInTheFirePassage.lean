import VerifiedTalmud.Catalog
/-! 60a:12–14. Order the sources as standing grain itself and then the two occurrences of or. Leave the other use of the noun unspecified. Division makes damage to an individual listed item sufficient. Rabbi Yehuda locates it earlier and treats the last repetition as stylistic. -/
namespace Talmud.TwoDisjunctionsInTheFirePassage
open Catalog

def paragraph12 : List String := ["ולר'", "יהודה", "דמחייב", "אנזקי", "טמון", "באש", "קמה", "למה", "לי", "לרבות", "כל", "בעלי", "קומה", "ורבנן", "לרבות", "כל", "בעלי", "קומה", "מנא", "להו", "נפקא", "להו", "מאו", "הקמה"]
def paragraph13 : List String := ["ורבי", "יהודה", "או", "מיבעי", "ליה", "לחלק", "ורבנן", "לחלק", "מנא", "להו", "נפקא", "להו", "מאו", "השדה"]
def paragraph14 : List String := ["ורבי", "יהודה", "איידי", "דכתב", "רחמנא", "או", "הקמה", "כתב", "או", "השדה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev readings (judah : Bool) := if judah then ["standing", "divide", "style"] else ["other", "standing", "divide"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ולר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 7 = ["קמה", "למה", "לי", "לרבות", "כל", "בעלי", "קומה"] ∧
     (words.drop 20).take 4 = ["נפקא", "להו", "מאו", "הקמה"]) ∧
    ((readings true)[0]? = (readings false)[1]? ∧ (readings true)[0]? = some "standing") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 6 = ["ורבי", "יהודה", "או", "מיבעי", "ליה", "לחלק"] ∧
     (words.drop 34).take 4 = ["נפקא", "להו", "מאו", "השדה"] ∧
     (words.drop 45).take 3 = ["כתב", "או", "השדה"]) ∧
    ((readings false)[2]? = (readings true)[1]? ∧ (readings false)[2]? = some "divide" ∧ (readings true)[2]? = some "style") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoDisjunctionsInTheFirePassage
