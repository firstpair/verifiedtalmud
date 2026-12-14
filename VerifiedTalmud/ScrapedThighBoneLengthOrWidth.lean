import VerifiedTalmud.Catalog
/-! 125a:12–14. The first flag marks a bone that was scraped, the second scraping along its length. Abaye holds that marrow inside does heal the outside, so an unscraped bone is impure in every way; the mishna speaks of a scraped bone. A bone scraped lengthwise is impure, one scraped across its width is pure (the mnemonic is a palm trunk). Rabbi Yoḥanan instead reads “touching” as overshadowing. -/
namespace Talmud.ScrapedThighBoneLengthOrWidth
open Catalog

def paragraph12 : List String := ["אביי", "אמר", "לעולם", "מוח", "מבפנים", "מעלה", "ארוכה", "מבחוץ", "והכא", "במאי", "עסקינן", "בששפה"]
def paragraph13 : List String := ["וכדרבי", "אלעזר", "דא\"ר", "אלעזר", "קולית", "ששפה", "לארכה", "טמאה", "לרחבה", "טהורה", "וסימניך", "דיקלא"]
def paragraph14 : List String := ["ורבי", "יוחנן", "אמר", "לעולם", "דאיכא", "כזית", "ומוח", "מבפנים", "מעלה", "ארוכה", "מבחוץ", "ומאי", "נוגע", "דקתני", "מאהיל"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev boneImpure (scraped lengthwise : Bool) := !scraped || lengthwise

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אביי", "אמר"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 12).take 2 = ["וכדרבי", "אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 4 = ["והכא", "במאי", "עסקינן", "בששפה"]) ∧
    (boneImpure false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 6 = ["קולית", "ששפה", "לארכה", "טמאה", "לרחבה", "טהורה"]) ∧
    (boneImpure s true = true ∧ boneImpure true false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ScrapedThighBoneLengthOrWidth
