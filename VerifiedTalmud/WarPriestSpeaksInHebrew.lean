import VerifiedTalmud.Catalog
/-! 42a:12–13. The first flag marks the verbal analogy of “and he shall speak” to “Moses spoke” at Sinai, the second the priest’s address to the people. Moses spoke there in the sacred tongue, so here too. The first flag marks a priest appointed for the task, the second one with an appointed superior above him. Like the officers, it is an appointed priest who has someone over him, so not the High Priest. -/
namespace Talmud.WarPriestSpeaksInHebrew
open Catalog

def paragraph12 : List String := ["גמ׳", "מאי", "קאמר", "הכי", "קאמר", "שנאמר", "ודבר", "ולהלן", "אומר", "(שמות", "יט,", "יט)", "משה", "ידבר", "והאלהים", "יעננו", "בקול", "מה", "להלן", "בלשון", "הקודש", "אף", "כאן", "בלשון", "הקודש"]
def paragraph13 : List String := ["תנו", "רבנן", "ונגש", "הכהן", "ודבר", "אל", "העם", "יכול", "כל", "כהן", "שירצה", "ת\"ל", "(דברים", "כ,", "ה)", "ודברו", "השוטרים", "מה", "שוטרים", "בממונה", "אף", "כהן", "בממונה", "ואימא", "כהן", "גדול", "דומיא", "דשוטר", "מה", "שוטר", "שיש", "ממונה", "על", "גביו", "אף", "כהן", "שיש", "ממונה", "על", "גביו"]

def words : List String := paragraph12 ++ paragraph13
abbrev speaksHebrew (analogyToSinai address : Bool) : Bool := analogyToSinai && address
abbrev qualifies (appointed hasSuperior : Bool) : Bool := appointed && hasSuperior

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 12).take 1 = ["משה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 17).take 8 = ["מה", "להלן", "בלשון", "הקודש", "אף", "כאן", "בלשון", "הקודש"]) ∧
    (speaksHebrew true a = a ∧ speaksHebrew false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 42).take 6 = ["מה", "שוטרים", "בממונה", "אף", "כהן", "בממונה"]) ∧
    (qualifies true s = s ∧ qualifies false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WarPriestSpeaksInHebrew
