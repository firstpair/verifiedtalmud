import VerifiedTalmud.Catalog
/-! 109b:16. The flag says whether ab initio. Even ab initio. -/
namespace Talmud.UdderEvenAbInitio
open Catalog

def words : List String := ["והא", "קתני", "שבשלו", "דיעבד", "אין", "לכתחלה", "לא", "ה\"ה", "דאפי'", "לכתחלה", "ואיידי", "דקא", "בעי", "למיתנא", "סיפא", "קבה"]

abbrev permitted2895 (abInitio : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["והא", "קתני", "שבשלו", "דיעבד", "אין", "לכתחלה", "לא"]) ∧
    (permitted2895 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 3 = ["ה\"ה", "דאפי'", "לכתחלה"]) ∧
    (permitted2895 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UdderEvenAbInitio
