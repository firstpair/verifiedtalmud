import VerifiedTalmud.Catalog
/-! 86b:3–5. Standing outside during the session of the study hall, when someone inside might need a teaching. Rabbi Abba might have heard it from his father Rabbi Ḥiyya bar Abba, who reviewed his learning before Rabbi Yoḥanan every thirty days. -/
namespace Talmud.WhichRulingCameLater
open Catalog

def paragraph3 : List String := ["הורה", "רבי", "כר\"מ", "והורה", "רבי", "כחכמים", "הי", "מינייהו", "דאחריתא"]
def paragraph4 : List String := ["תא", "שמע", "דרבי", "אבא", "בריה", "דרבי", "חייא", "בר", "אבא", "ורבי", "זירא", "הוו", "קיימי", "בשוקא", "דקיסרי", "אפתחא", "דבי", "מדרשא", "נפק", "רבי", "אמי", "אשכחינהו", "אמר", "להו", "לאו", "אמינא", "לכו", "בעידן", "בי", "מדרשא", "לא", "תקימו", "אבראי", "דילמא", "איכא", "אינש", "דמיצטרכא", "ליה", "שמעתא", "ואתי", "לאיטרודי"]
def paragraph5 : List String := ["רבי", "זירא", "על", "רבי", "אבא", "לא", "על", "יתבי", "וקא", "מיבעיא", "להו", "הי", "מינייהו", "אחריתא", "אמר", "להו", "רבי", "זירא", "לא", "שבקתון", "לי", "דאישייליה", "לסבא", "דילמא", "שמיע", "ליה", "מאבוה", "ואבוה", "מיניה", "דרבי", "יוחנן", "דרבי", "חייא", "בר", "אבא", "כל", "תלתין", "יומין", "קא", "מהדר", "תלמודיה", "קמיה", "דר'", "יוחנן"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev rebukedFor (sessionTime standingOutside : Bool) := sessionTime && standingOutside
abbrev heardFrom (p : Person) : Option Person := if p = «rabbi-abba-b-r-hiyya-b-abba» then some «rabbi-chiyya-b-abba» else if p = «rabbi-chiyya-b-abba» then some «rabbi-yochanan-b-napacha» else none

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 2 = ["הורה", "רבי"]) else
  if p = «rabbi-abba-b-r-hiyya-b-abba» then decide ((words.drop 11).take 7 = ["דרבי", "אבא", "בריה", "דרבי", "חייא", "בר", "אבא"]) else
  if p = «rav-zera» then decide ((words.drop 18).take 2 = ["ורבי", "זירא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 28).take 2 = ["רבי", "אמי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 81).take 5 = ["דרבי", "חייא", "בר", "אבא", "כל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 79).take 2 = ["דרבי", "יוחנן"]) else
  false

theorem textualCase (s o : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-abba-b-r-hiyya-b-abba» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 6 = ["בעידן", "בי", "מדרשא", "לא", "תקימו", "אבראי"]) ∧
    (rebukedFor s o = true ↔ s = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-abba-b-r-hiyya-b-abba» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 73).take 8 = ["דילמא", "שמיע", "ליה", "מאבוה", "ואבוה", "מיניה", "דרבי", "יוחנן"]) ∧
    (heardFrom «rabbi-abba-b-r-hiyya-b-abba» = some «rabbi-chiyya-b-abba» ∧ heardFrom «rabbi-chiyya-b-abba» = some «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhichRulingCameLater
