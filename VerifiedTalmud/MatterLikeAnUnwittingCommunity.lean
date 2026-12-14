import VerifiedTalmud.Catalog
/-! 87a:7. By a verbal analogy on “matter”, the same word used of the unwitting sin of the community. Rabbi Meir is written abbreviated and is not linked. One for which intentional violation brings karet and unwitting violation a sin offering. The flags say these two conditions hold. -/
namespace Talmud.MatterLikeAnUnwittingCommunity
open Catalog

def words : List String := ["מאי", "טעמא", "דר\"מ", "גמר", "דבר", "דבר", "כתיב", "הכא", "(דברים", "יז,", "ח)", "כי", "יפלא", "ממך", "דבר", "למשפט", "וכתיב", "התם", "(ויקרא", "ד,", "יג)", "ונעלם", "דבר", "מעיני", "הקהל", "מה", "להלן", "דבר", "שחייב", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת", "אף", "כאן", "דבר", "שחייב", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת"]

abbrev elderLiable (karetIfIntentional sinOfferingIfUnwitting : Bool) : Bool := karetIfIntentional && sinOfferingIfUnwitting

theorem textualCase  :
    ((words.drop 3).take 3 = ["גמר", "דבר", "דבר"]) ∧
    (elderLiable true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 27).take 8 = ["דבר", "שחייב", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת"]) ∧
    (elderLiable true false = false ∧ elderLiable false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MatterLikeAnUnwittingCommunity
