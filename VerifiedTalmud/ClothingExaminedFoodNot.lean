import VerifiedTalmud.Catalog
/-! 9a:8–9. A true flag denotes a request for clothing and a false flag a request for food. The reverse rule is the one discussed just before this span. The baraita taught in accordance with Rav Yehuda checks a request to be clothed and not a request to be fed. -/
namespace Talmud.ClothingExaminedFoodNot
open Catalog

def paragraph8 : List String := ["ורב", "יהודה", "אמר", "בודקין", "לכסות", "ואין", "בודקין", "למזונות", "אי", "בעית", "אימא", "סברא", "ואי", "בעית", "אימא", "קרא"]
def paragraph9 : List String := ["אי", "בעית", "אימא", "סברא", "האי", "קמצערא", "ליה", "והאי", "לא", "קמצערא", "ליה", "אי", "בעית", "אימא", "קרא", "הכא", "כתיב", "הלא", "פרוס", "לרעב", "לחמך", "פרוס", "לאלתר", "וכדקרינן", "והתם", "כתיב", "כי", "תראה", "ערום", "וכסיתו", "כשיראה", "לך", "תניא", "כוותיה", "דרב", "יהודה", "אמר", "כסוני", "בודקין", "אחריו", "פרנסוני", "אין", "בודקין"]

def words : List String := paragraph8 ++ paragraph9
abbrev yehudaExamines (clothing : Bool) := clothing
abbrev reversed (clothing : Bool) := !clothing

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 2 = ["ורב", "יהודה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 5 = ["בודקין", "לכסות", "ואין", "בודקין", "למזונות"]) ∧
    (yehudaExamines c ≠ reversed c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 52).take 7 = ["אמר", "כסוני", "בודקין", "אחריו", "פרנסוני", "אין", "בודקין"]) ∧
    (yehudaExamines c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ClothingExaminedFoodNot
