import VerifiedTalmud.Catalog
/-! 7b:13–14. Only for absence of awareness of the matter together with an unwitting act. The flags mark the two. Through the analogy “from the eyes of” here and there, idol worship follows the other mitzvot: an unwitting act without the erroneous ruling is not enough. -/
namespace Talmud.UnawareOfTheMatterAndTheAct
open Catalog

def paragraph13 : List String := ["ולא", "בעבודת", "כוכבים", "אלא", "על", "העלם", "דבר", "עם", "שגגת", "מעשה:", "מנלן"]
def paragraph14 : List String := ["דת\"ר", "לפי", "שיצאה", "עבודת", "כוכבים", "לדון", "בעצמה", "יכול", "יהו", "חייבין", "על", "שגגת", "המעשה", "נאמר", "כאן", "מעיני", "ונאמר", "להלן", "מעיני", "מה", "להלן", "אין", "חייבין", "אלא", "על", "העלם", "דבר", "עם", "שגגת", "מעשה", "אף", "כאן", "אין", "חייבין", "אלא", "על", "העלם", "דבר", "עם", "שגגת", "מעשה"]

def words : List String := paragraph13 ++ paragraph14
abbrev liable (unawareOfMatter unwittingAct : Bool) : Bool := unawareOfMatter && unwittingAct

theorem textualCase (u : Bool) :
    ((words.drop 0).take 10 = ["ולא", "בעבודת", "כוכבים", "אלא", "על", "העלם", "דבר", "עם", "שגגת", "מעשה:"]) ∧
    (liable true false = false ∧ liable u true = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (a : Bool) :
    ((words.drop 18).take 6 = ["יכול", "יהו", "חייבין", "על", "שגגת", "המעשה"]) ∧
    (liable false a = false ∧ liable true true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.UnawareOfTheMatterAndTheAct
