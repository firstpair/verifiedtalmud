import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 92a:24. The first flag marks a rich owner, the second a basket of gold or silver. The rich bring them in gold and silver baskets, which are returned to them. The first flag marks a rich owner, the second a wicker basket. The poor bring wicker baskets, and both basket and fruits go to the priests: poverty follows the poor. -/
namespace Talmud.PovertyFollowsThePoorBaskets
open Catalog

def words : List String := ["אמר", "ליה", "רבא", "לרבה", "בר", "מרי", "מנא", "הא", "מילתא", "דאמרי", "אינשי", "בתר", "עניא", "אזלא", "עניותא", "אמר", "ליה", "דתנן", "עשירים", "מביאין", "בכורים", "בקלתות", "של", "זהב", "ושל", "כסף", "ועניים", "בסלי", "נצרים", "של", "ערבה", "קלופה", "הסלים", "והבכורים", "נותנים", "לכהנים", "אמר", "ליה", "את", "אמרת", "מהתם", "ואנא", "אמינא", "מהכא"]

abbrev keepsBasket (rich gold : Bool) : Bool := rich && gold
abbrev priestGetsBasket (rich wicker : Bool) : Bool := !rich && wicker

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rabbah-b-mari» then decide ((words.drop 3).take 3 = ["לרבה", "בר", "מרי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     (words.drop 18).take 8 = ["עשירים", "מביאין", "בכורים", "בקלתות", "של", "זהב", "ושל", "כסף"]) ∧
    (keepsBasket true g = g ∧ keepsBasket false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     (words.drop 32).take 4 = ["הסלים", "והבכורים", "נותנים", "לכהנים"]) ∧
    (priestGetsBasket false w = w ∧ priestGetsBasket true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.PovertyFollowsThePoorBaskets
