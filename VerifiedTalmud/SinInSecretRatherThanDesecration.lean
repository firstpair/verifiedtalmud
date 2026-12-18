import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 40a:16. The first flag marks a transgression in private, the second a public desecration of God’s name. Of the two, the private transgression is preferable; neither is permitted. Plain Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama. The first flag marks idol worship, which the verse states sarcastically, the second profaning God’s holy name, which it forbids outright. The warning attaches to the second flag whatever the first. -/
namespace Talmud.SinInSecretRatherThanDesecration
open Catalog

def words : List String := ["אמר", "רבי", "אבהו", "משום", "רבי", "חנינא", "נוח", "לו", "לאדם", "שיעבור", "עבירה", "בסתר", "ואל", "יחלל", "שם", "שמים", "בפרהסיא", "שנאמר", "(יחזקאל", "כ,", "לט)", "ואתם", "בית", "ישראל", "כה", "אמר", "ה'", "איש", "גילוליו", "לכו", "עבדו", "[ואחר]", "אם", "אינכם", "שומעים", "אלי", "ואת", "שם", "קדשי", "לא", "תחללו"]

abbrev preferable (secret desecratesInPublic : Bool) := secret && !desecratesInPublic
abbrev verseWarnsAgainst (_idolatry profaneName : Bool) := profaneName

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "אבהו"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 3).take 3 = ["משום", "רבי", "חנינא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 18).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase (s : Bool) :
    (participant «ezekiel» = true) ∧
    ((inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 6).take 11 = ["נוח", "לו", "לאדם", "שיעבור", "עבירה", "בסתר", "ואל", "יחלל", "שם", "שמים", "בפרהסיא"]) ∧
    (preferable true false = true ∧ preferable s true = false ∧ preferable false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i : Bool) :
    (participant «ezekiel» = true) ∧
    ((inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 36).take 5 = ["ואת", "שם", "קדשי", "לא", "תחללו"]) ∧
    (verseWarnsAgainst i true = true ∧ verseWarnsAgainst i false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.SinInSecretRatherThanDesecration
