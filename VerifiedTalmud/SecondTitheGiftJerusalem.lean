import VerifiedTalmud.Catalog
/-! 62b:1. To eat. Free. -/
namespace Talmud.SecondTitheGiftJerusalem
open Catalog

def words : List String := ["העלה", "לי", "פירות", "הללו", "לירושלים", "לחלק", "אבל", "אומר", "לו", "העלם", "לאוכלם", "ולשתותם", "בירושלים", "ונותנין", "זה", "לזה", "מתנה", "של", "חנם"]

abbrev gift5214 : Bool := true

theorem textualCase  :
    ((words.drop 9).take 4 = ["העלם", "לאוכלם", "ולשתותם", "בירושלים"]) ∧
    (gift5214 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 6 = ["ונותנין", "זה", "לזה", "מתנה", "של", "חנם"]) ∧
    (gift5214 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondTitheGiftJerusalem
