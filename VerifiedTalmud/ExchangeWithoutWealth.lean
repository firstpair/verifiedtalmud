import VerifiedTalmud.Catalog
/-! 30a:9. The repeated noun is dog. The opening phrase uses price and the gloss uses exchange. The words without wealth precede the reference to prices. The baraita uses their coexistence to support exchange in kind. -/
namespace Talmud.ExchangeWithoutWealth
open Catalog

def words : List String := ["גמ׳", "ת\"ר", "מחיר", "כלב", "זהו", "חליפי", "כלב", "וכן", "הוא", "אומר", "(תהלים", "מד,", "יג)", "תמכר", "עמך", "בלא", "הון", "ולא", "רבית", "במחיריהם"]

abbrev gloss309 := (words.drop 2).take 5
abbrev support309 := words.drop 13

theorem textualCase  :
    ((words.drop 2).take 5 = ["מחיר", "כלב", "זהו", "חליפי", "כלב"]) ∧
    (gloss309 = ["מחיר","כלב","זהו","חליפי","כלב"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 7 = ["תמכר", "עמך", "בלא", "הון", "ולא", "רבית", "במחיריהם"]) ∧
    ((support309.drop 2).take 2 = ["בלא","הון"] ∧ support309.getLast? = some "במחיריהם") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExchangeWithoutWealth
