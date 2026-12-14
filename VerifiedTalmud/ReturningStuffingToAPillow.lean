import VerifiedTalmud.Catalog
/-! 48a:9. Returning stuffing that fell out of a pillow; the second flag marks putting in new stuffing, which this permission does not cover. The objector, Rav Ḥanan bar Ḥisda, is not named in the model: his catalog entry is spelled with “bar Rav Ḥisda”. One may not put stuffing into a pillow on a Festival, and all the more so on Shabbat; the ban holds on Shabbat whatever the Festival flag. -/
namespace Talmud.ReturningStuffingToAPillow
open Catalog

def words : List String := ["רב", "חסדא", "שרא", "לאהדורי", "אודרא", "לבי", "סדיא", "בשבתא", "איתיביה", "רב", "חנן", "בר", "חסדא", "לרב", "חסדא", "מתירין", "בית", "הצואר", "בשבת", "אבל", "לא", "פותחין", "ואין", "נותנין", "את", "המוכין", "לא", "לתוך", "הכר", "ולא", "לתוך", "הכסת", "ביו\"ט", "ואין", "צריך", "לומר", "בשבת"]

abbrev hisdaPermits (returning newStuffing : Bool) := returning && !newStuffing
abbrev baraitaForbids (onFestival onShabbat : Bool) := onFestival || onShabbat

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["רב", "חסדא", "שרא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 8 = ["רב", "חסדא", "שרא", "לאהדורי", "אודרא", "לבי", "סדיא", "בשבתא"]) ∧
    (hisdaPermits true false = true ∧ hisdaPermits r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 33).take 4 = ["ואין", "צריך", "לומר", "בשבת"]) ∧
    (baraitaForbids f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ReturningStuffingToAPillow
