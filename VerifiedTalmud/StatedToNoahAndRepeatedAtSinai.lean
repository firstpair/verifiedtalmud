import VerifiedTalmud.Catalog
/-! 59a:11–12. Applies to: 0 not given to Noah, 1 Israel alone, 2 both. A commandment stated to Noah and repeated at Sinai applies to both, says Rabbi Yosei son of Rabbi Ḥanina. Israel alone; the only example is the sciatic nerve, following the Tanna Rabbi Yehuda (that it was prohibited to Jacob’s sons). -/
namespace Talmud.StatedToNoahAndRepeatedAtSinai
open Catalog

def paragraph11 : List String := ["כדר'", "יוסי", "בר'", "חנינא", "דא\"ר", "יוסי", "בר'", "חנינא", "כל", "מצוה", "שנאמרה", "לבני", "נח", "ונשנית", "בסיני", "לזה", "ולזה", "נאמרה"]
def paragraph12 : List String := ["לבני", "נח", "ולא", "נשנית", "בסיני", "לישראל", "נאמרה", "ולא", "לבני", "נח", "ואנו", "אין", "לנו", "אלא", "גיד", "הנשה", "ואליבא", "דר'", "יהודה"]

def words : List String := paragraph11 ++ paragraph12
abbrev appliesTo (toNoah repeated : Bool) : Nat := if !toNoah then 0 else if repeated then 2 else 1
abbrev israelOnly : Nat := 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 4).take 4 = ["דא\"ר", "יוסי", "בר'", "חנינא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 34).take 3 = ["ואליבא", "דר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 10 = ["כל", "מצוה", "שנאמרה", "לבני", "נח", "ונשנית", "בסיני", "לזה", "ולזה", "נאמרה"]) ∧
    (appliesTo true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 6 = ["ואנו", "אין", "לנו", "אלא", "גיד", "הנשה"]) ∧
    (appliesTo true false = israelOnly) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StatedToNoahAndRepeatedAtSinai
