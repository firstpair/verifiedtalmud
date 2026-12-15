import VerifiedTalmud.Catalog
/-! 7b:10–11. The first flag marks absence of awareness of the matter (the erroneous ruling), the second unwitting action by the public on its basis; the court is liable only for both together. The verse writes both “err” and “the matter be hidden”; without absence of awareness (first flag false) there is no liability, however the public acted. -/
namespace Talmud.UnawarenessWithUnwittingAction
open Catalog

def paragraph10 : List String := ["מתני׳", "אין", "חייבין", "אלא", "על", "העלם", "דבר", "עם", "שגגת", "המעשה", "וכן", "המשיח", "ולא", "בעבודת", "כוכבים", "אין", "חייבין", "אלא", "על", "העלם", "דבר", "עם", "שגגת", "המעשה:"]
def paragraph11 : List String := ["גמ׳", "מנלן", "דתנו", "רבנן", "ישגו", "יכול", "יהו", "חייבין", "על", "שגגת", "מעשה", "ת\"ל", "ישגו", "ונעלם", "דבר", "אין", "חייבין", "אלא", "על", "העלם", "דבר", "עם", "שגגת", "מעשה:"]

def words : List String := paragraph10 ++ paragraph11
abbrev courtLiable (unawareOfMatter unwittingAction : Bool) := unawareOfMatter && unwittingAction

theorem textualCase (u : Bool) :
    ((words.drop 1).take 9 = ["אין", "חייבין", "אלא", "על", "העלם", "דבר", "עם", "שגגת", "המעשה"]) ∧
    (courtLiable u true = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (a : Bool) :
    ((words.drop 35).take 4 = ["ת\"ל", "ישגו", "ונעלם", "דבר"]) ∧
    (courtLiable false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.UnawarenessWithUnwittingAction
