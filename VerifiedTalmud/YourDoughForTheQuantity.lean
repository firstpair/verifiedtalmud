import VerifiedTalmud.Catalog
/-! 135b:10–11. The flag says whether one derives from teruma. For the quantity. -/
namespace Talmud.YourDoughForTheQuantity
open Catalog

def paragraph10 : List String := ["אלא", "טעמא", "דכתיב", "עריסותיכם", "הא", "לאו", "הכי", "הוה", "אמינא", "נילף", "ראשית", "ראשית", "מראשית", "הגז", "אדרבה", "נילף", "מתרומה"]
def paragraph11 : List String := ["ה\"נ", "אלא", "עריסותיכם", "למה", "לי", "כדי", "עריסותיכם"]

def words : List String := paragraph10 ++ paragraph11
abbrev partnersLiable3201 (fromTeruma : Bool) : Bool := fromTeruma

theorem textualCase  :
    ((words.drop 14).take 3 = ["אדרבה", "נילף", "מתרומה"]) ∧
    (partnersLiable3201 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 7 = ["ה\"נ", "אלא", "עריסותיכם", "למה", "לי", "כדי", "עריסותיכם"]) ∧
    (partnersLiable3201 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YourDoughForTheQuantity
