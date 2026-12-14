import VerifiedTalmud.Catalog
/-! 33a:6–7. The first flag marks communal prayer, the second that the request is in Aramaic. The mishna’s any language holds for the community; Rabbi Yoḥanan’s warning concerns an individual, whose Aramaic request the angels do not attend. Rav Yehuda (rav-yehudah-b-yechezkel) grounds it in Rabbi Yoḥanan’s statement that the ministering angels do not recognize Aramaic. An individual’s Aramaic request is the case that fails. -/
namespace Talmud.PrayerInAramaicAndTheAngels
open Catalog

def paragraph6 : List String := ["ותפלה", "בכל", "לשון", "והאמר", "רב", "יהודה", "לעולם", "אל", "ישאל", "אדם", "צרכיו", "בלשון", "ארמית", "דאמר", "רבי", "יוחנן", "כל", "השואל", "צרכיו", "בלשון", "ארמי", "אין", "מלאכי", "השרת", "נזקקין", "לו", "לפי", "שאין", "מלאכי", "השרת", "מכירין", "בלשון", "ארמי"]
def paragraph7 : List String := ["לא", "קשיא", "הא", "ביחיד", "הא", "בצבור"]

def words : List String := paragraph6 ++ paragraph7
abbrev anyLanguage (communal aramaic : Bool) : Bool := communal || !aramaic
abbrev citedFrom (p : Person) : Option Person := if p = «rav-yehudah-b-yechezkel» then some «rabbi-yochanan-b-napacha» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 3 = ["והאמר", "רב", "יהודה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 3 = ["דאמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (c a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 6 = ["לא", "קשיא", "הא", "ביחיד", "הא", "בצבור"]) ∧
    (anyLanguage c a = true ↔ (c = true ∨ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 7 = ["לעולם", "אל", "ישאל", "אדם", "צרכיו", "בלשון", "ארמית"]) ∧
    (citedFrom «rav-yehudah-b-yechezkel» = some «rabbi-yochanan-b-napacha» ∧ anyLanguage false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrayerInAramaicAndTheAngels
