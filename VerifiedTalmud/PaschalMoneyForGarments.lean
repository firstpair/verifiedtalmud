import VerifiedTalmud.Catalog
/-! 90a:16–17. The first flag marks Rabbi Yehuda HaNasi and the second a purchase of clothing. The rabbis limit the verse to the lamb. Abaye refers to this interpretation. No other sage is marked. -/
namespace Talmud.PaschalMoneyForGarments
open Catalog

def paragraph16 : List String := ["וחד", "אמר", "במצה", "ומרור", "נמי", "כולי", "עלמא", "לא", "פליגי", "דכתיב", "(שמות", "יב,", "ח)", "על", "מצות", "ומרורים", "יאכלוהו", "דכיון", "דמכשירין", "דפסח", "נינהו", "כפסח", "דמי", "כי", "פליגי", "ליקח", "בו", "חלוק", "ליקח", "בו", "טלית", "רבנן", "סברי", "מהיות", "משה", "אמר", "רחמנא", "החייהו", "לשה", "ורבי", "סבר", "החיה", "עצמך", "משה"]
def paragraph17 : List String := ["ולאביי", "דאמר", "אי", "לאו", "דאוקמה", "רבי", "אושעיא", "לההיא", "בממנה", "זונה", "על", "פסחו", "ורבי", "היא", "הוי", "מוקמינן", "לה", "בקדשים", "קלים", "ואליבא", "דר\"י", "הגלילי", "דאמר", "קדשים", "[קלים]", "ממון", "בעלים", "הוא", "אבל", "בפסח", "לא", "משייר", "איניש"]

def words : List String := paragraph16 ++ paragraph17
abbrev mayBuy (rabbi garment : Bool) := rabbi || !garment
abbrev interpreter (p : Person) : Bool := decide (p = «rabbi-oshaya»)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 39).take 2 = ["ורבי", "סבר"]) else
  if p = «abaye» then decide ((words.drop 44).take 1 = ["ולאביי"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 50).take 1 = ["אושעיא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 25).take 6 = ["ליקח", "בו", "חלוק", "ליקח", "בו", "טלית"]) ∧
    (mayBuy r true = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 48).take 8 = ["דאוקמה", "רבי", "אושעיא", "לההיא", "בממנה", "זונה", "על", "פסחו"]) ∧
    (interpreter «rabbi-oshaya» = true ∧ ∀ p : Person, interpreter p = true → p = «rabbi-oshaya») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, fun p h => of_decide_eq_true h⟩

end Talmud.PaschalMoneyForGarments
