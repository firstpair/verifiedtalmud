import VerifiedTalmud.Catalog
/-! 99b:9. No: the day of death holds the following night by rabbinic law, so he is still an acute mourner that evening. Rav Asi is taken as the Babylonian Rav Assi (I), the catalog entry for רב אסי. Yes: the day of burial does not hold its night, so in the evening he may partake. -/
namespace Talmud.MournerBurialDayNight
open Catalog

def words : List String := ["רב", "אסי", "אמר", "ל\"ק", "כאן", "שמת", "לו", "מת", "בארבעה", "עשר", "וקברו", "בארבעה", "עשר", "כאן", "שמת", "לו", "מת", "בשלשה", "עשר", "וקברו", "בארבעה", "עשר", "יום", "קבורה", "לא", "תפיס", "לילו", "מדרבנן"]

abbrev mayEat (deathDay burialDay : Nat) : Bool := deathDay != burialDay

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 0).take 3 = ["רב", "אסי", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rav-assi» = true ∧
     (words.drop 4).take 9 = ["כאן", "שמת", "לו", "מת", "בארבעה", "עשר", "וקברו", "בארבעה", "עשר"]) ∧
    (mayEat 14 14 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-assi» = true ∧
     (words.drop 22).take 6 = ["יום", "קבורה", "לא", "תפיס", "לילו", "מדרבנן"]) ∧
    (mayEat 13 14 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MournerBurialDayNight
