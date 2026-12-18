import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 25b:14. Rabbi Zeira says that both heard it and that Rav Beivai spoke first. The underlying testimony is attributed to Rabbi Neḥunya. Rabbi Yoḥanan is the source before whom both sat, not a transmitter in his own name. -/
namespace Talmud.BiviCreditedTeaching
open Catalog

def words : List String := ["והתניא", "משום", "רבותינו", "העידו", "סנדל", "צריך", "צורת", "פנים", "אמר", "רב", "ביבי", "בר", "אביי", "אמר", "רבי", "יוחנן", "מעדותו", "של", "רבי", "נחוניא", "נשנית", "משנה", "זו", "אמר", "רבי", "זעירא", "זכה", "בה", "רב", "ביבי", "בשמעתיה", "דאנא", "והוא", "הוינא", "יתבינן", "קמיה", "דרבי", "יוחנן", "כי", "אמרה", "להא", "שמעתא", "וקדם", "איהו", "ואמר", "וזכה", "בה"]

abbrev credited (p : Person) : Bool := decide (p = «rav-bivi-b-abaye»)

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi-b-abaye» then decide ((words.drop 10).take 3 = ["ביבי", "בר", "אביי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 1 = ["יוחנן"]) else
  if p = «rav-zera» then decide ((words.drop 25).take 1 = ["זעירא"]) else
  if p = «nehunya-testimony-niddah» then decide ((words.drop 18).take 2 = ["רבי", "נחוניא"]) else
  false

theorem textualCase  :
    (inPassage «nehunya-testimony-niddah» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 42).take 5 = ["וקדם", "איהו", "ואמר", "וזכה", "בה"]) ∧
    (credited «rav-bivi-b-abaye» = true ∧ credited «rav-zera» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 31).take 7 = ["דאנא", "והוא", "הוינא", "יתבינן", "קמיה", "דרבי", "יוחנן"]) ∧
    (credited «rabbi-yochanan-b-napacha» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BiviCreditedTeaching
