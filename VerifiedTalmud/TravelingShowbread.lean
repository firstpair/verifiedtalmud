import VerifiedTalmud.Catalog
/-! 95a:3–7. Preserve the anonymity of the two positions. A true flag assigns the disqualifying view to Rabbi Yoḥanan, a false flag assigns it to Rabbi Yehoshua ben Levi. Model Rav Dimi’s distinction explicitly. -/
namespace Talmud.TravelingShowbread
open Catalog

def namesAndViews : List String := ["רבי", "יוחנן", "ורבי", "יהושע", "בן", "לוי", "חד", "אמר", "נפסל", "וחד", "אמר", "אינו", "נפסל"]
def correction : List String := ["ואידך", "נמי", "הא", "כתיב", "ולחם", "התמיד", "עליו", "יהיה", "אלא", "כי", "אתא", "רב", "דימי", "אמר", "במסודר", "דכולי", "עלמא", "לא", "פליגי", "אלא", "כי", "פליגי", "במסולק"]

def invalid (p : Person) (removed first : Bool) :=
  removed && ((p = «rabbi-yochanan-b-napacha» && first) || (p = «rabbi-yehoshua-b-levi» && !first))
theorem disagreement (removed first : Bool) :
    invalid «rabbi-yochanan-b-napacha» removed first ≠ invalid «rabbi-yehoshua-b-levi» removed first ↔ removed = true := by
  cases removed <;> cases first <;> decide
theorem swap (removed first : Bool) :
    invalid «rabbi-yochanan-b-napacha» removed first = invalid «rabbi-yehoshua-b-levi» removed (!first) ∧
    invalid «rabbi-yehoshua-b-levi» removed first = invalid «rabbi-yochanan-b-napacha» removed (!first) := by
  cases removed <;> cases first <;> decide
theorem wording : namesAndViews.drop 6 = ["חד","אמר","נפסל","וחד","אמר","אינו","נפסל"] ∧
    correction.drop 17 = ["לא","פליגי","אלא","כי","פליגי","במסולק"] := by decide

end Talmud.TravelingShowbread
