import VerifiedTalmud.Catalog
/-! 119a:1–2. The flag records that the litigant is as dear to him as himself, which he says of a Torah scholar. Count the three se’a of cakes in the story of Rabba bar Rav Huna’s visit. -/
namespace Talmud.HonoringScholarsAndShabbat
open Catalog

def paragraph1 : List String := ["עבידנא", "יומא", "טבא", "לרבנן", "אמר", "רבא", "תיתי", "לי", "דכי", "אתא", "צורבא", "מרבנן", "לקמאי", "לדינא", "לא", "מזיגנא", "רישי", "אבי", "סדיא", "כמה", "דלא", "מהפיכנא", "בזכותי'", "אמר", "מר", "בר", "רב", "אשי", "פסילנא", "ליה", "לצורבא", "מרבנן", "לדינא", "מ\"ט", "דחביב", "עלי", "כגופאי", "ואין", "אדם", "רואה", "חובה", "לעצמו"]
def paragraph2 : List String := ["רבי", "חנינא", "מיעטף", "וקאי", "אפניא", "דמעלי", "שבתא", "אמר", "בואו", "ונצא", "לקראת", "שבת", "המלכה", "רבי", "ינאי", "לביש", "מאניה", "מעלי", "שבת", "ואמר", "בואי", "כלה", "בואי", "כלה", "רבה", "בר", "רב", "הונא", "איקלע", "לבי", "רבה", "בר", "רב", "נחמן", "קריבו", "ליה", "תלת", "סאוי", "טחיי", "א\"ל", "מי", "הוה", "ידעיתון", "דאתינא", "אמרו", "ליה", "מי", "עדיפת", "לן", "מינה"]

def words : List String := paragraph1 ++ paragraph2
abbrev fitToJudge (dearAsSelf : Bool) := !dearAsSelf

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 2 = ["אמר", "רבא"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 24).take 4 = ["מר", "בר", "רב", "אשי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 43).take 1 = ["חנינא"]) else
  if p = «rabbi-yannai» then decide ((words.drop 56).take 1 = ["ינאי"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 66).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rebbi-abba-b-rav-nahman» then decide ((words.drop 72).take 4 = ["רבה", "בר", "רב", "נחמן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rebbi-abba-b-rav-nahman» = true ∧
     (words.drop 37).take 5 = ["ואין", "אדם", "רואה", "חובה", "לעצמו"]) ∧
    (fitToJudge d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rebbi-abba-b-rav-nahman» = true ∧
     (words.drop 78).take 3 = ["תלת", "סאוי", "טחיי"]) ∧
    (n = 3 → 2 < n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HonoringScholarsAndShabbat
