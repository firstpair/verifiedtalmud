import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 55a:1–3. Use the indexed Avdimi bar Hama and retain the full patronymic in the quotation. Record ascent and crossing in that order. Group self-exaltation and haughtiness together for this comparison. Contrast Rava’s presumption of exhaustive knowledge with Yohanan’s preoccupation with trade. -/
namespace Talmud.ThreeReadingsOfHeavenAndSea
open Catalog

def paragraph1 : List String := ["והיינו", "דאמר", "אבדימי", "בר", "חמא", "בר", "דוסא", "מאי", "דכתיב", "(דברים", "ל,", "יב)", "לא", "בשמים", "היא", "ולא", "מעבר", "לים", "היא", "לא", "בשמים", "היא", "שאם", "בשמים", "היא", "אתה", "צריך", "לעלות", "אחריה", "ואם", "מעבר", "לים", "היא", "אתה", "צריך", "לעבור", "אחריה"]
def paragraph2 : List String := ["רבא", "אמר", "לא", "בשמים", "היא", "לא", "תמצא", "במי", "שמגביה", "דעתו", "עליה", "כשמים", "ולא", "תמצא", "במי", "שמרחיב", "דעתו", "עליה", "כים"]
def paragraph3 : List String := ["רבי", "יוחנן", "אמר", "לא", "בשמים", "היא", "לא", "תמצא", "בגסי", "רוח", "ולא", "מעבר", "לים", "היא", "לא", "תמצא", "לא", "בסחרנים", "ולא", "בתגרים:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev speakers := [«rav-avdimi-b-hama»,«rava»,«rabbi-yochanan-b-napacha»]
abbrev pursuit (heaven sea : Bool) := (heaven,sea)
abbrev obstacle (pride other : Bool) := pride || other

def inPassage (p : Person) : Bool :=
  if p = «rav-avdimi-b-hama» then decide ((words.drop 2).take 5 = ["אבדימי", "בר", "חמא", "בר", "דוסא"]) else
  if p = «rava» then decide ((words.drop 37).take 1 = ["רבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 56).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-avdimi-b-hama» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 5 = ["אבדימי", "בר", "חמא", "בר", "דוסא"] ∧
     (words.drop 25).take 4 = ["אתה", "צריך", "לעלות", "אחריה"] ∧
     (words.drop 33).take 4 = ["אתה", "צריך", "לעבור", "אחריה"]) ∧
    (speakers.Nodup ∧ pursuit true false = (true,false) ∧ pursuit false true = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p knowsAll busy : Bool) :
    (inPassage «rav-avdimi-b-hama» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 37).take 2 = ["רבא", "אמר"] ∧
     (words.drop 45).take 4 = ["שמגביה", "דעתו", "עליה", "כשמים"] ∧
     (words.drop 52).take 4 = ["שמרחיב", "דעתו", "עליה", "כים"] ∧
     (words.drop 56).take 3 = ["רבי", "יוחנן", "אמר"] ∧
     (words.drop 64).take 2 = ["בגסי", "רוח"] ∧
     (words.drop 73).take 3 = ["בסחרנים", "ולא", "בתגרים:"]) ∧
    (obstacle p knowsAll ≠ obstacle p busy ↔ p = false ∧ knowsAll ≠ busy) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases knowsAll <;> cases busy <;> decide

end Talmud.ThreeReadingsOfHeavenAndSea
