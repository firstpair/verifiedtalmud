import VerifiedTalmud.Catalog
/-! 25b:12. Record the attribution. Rabbi Tzadok is not modeled as a person because the catalog lists two sages of that name. The chain here has one link. The case came before the Sages in the Chamber of Hewn Stone, who ruled it valid. -/
namespace Talmud.TzadokTestimonySource
open Catalog

def words : List String := ["ואמר", "רבי", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "מעדותו", "של", "רבי", "צדוק", "נישנית", "משנה", "זו", "דתנן", "העיד", "רבי", "צדוק", "על", "הזוחלין", "שקילחן", "בעלי", "אגוזין", "שהן", "כשירין", "זה", "היה", "מעשה", "באוהלייא", "ובא", "מעשה", "לפני", "חכמים", "בלשכת", "הגזית", "והכשירו"]

abbrev source (p : Person) : Option Person := if p = «rabbi-chiyya-b-abba» then some «rabbi-yochanan-b-napacha» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 2).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 8 = ["ואמר", "רבי", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן"]) ∧
    (source «rabbi-chiyya-b-abba» = some «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 7 = ["ובא", "מעשה", "לפני", "חכמים", "בלשכת", "הגזית", "והכשירו"]) ∧
    (source «rabbi-yochanan-b-napacha» = none ∧ source «rabbi-chiyya-b-abba» ≠ source «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TzadokTestimonySource
