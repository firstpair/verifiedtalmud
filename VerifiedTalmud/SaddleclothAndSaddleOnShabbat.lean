import VerifiedTalmud.Catalog
/-! 53a:1–3. The flags say the item is a saddlecloth (not a saddle), that it was tied on before Shabbat, and that Rabban Shimon ben Gamliel’s view is followed. Shmuel requires it to be tied on from Shabbat eve; Rav Naḥman finds this implied in the mishna. The first tanna forbids a saddle even if tied on before Shabbat; Rabban Shimon ben Gamliel, the Tanna (taken as the second of that name), permits a saddle too when it was tied on before Shabbat. -/
namespace Talmud.SaddleclothAndSaddleOnShabbat
open Catalog

def paragraph1 : List String := ["גמ׳", "אמר", "שמואל", "והוא", "שקשורה", "לו", "מע\"ש", "אמר", "רב", "נחמן", "מתני'", "נמי", "דיקא", "דקתני", "אין", "החמור", "יוצא", "במרדעת", "בזמן", "שאינה", "קשורה", "לו"]
def paragraph2 : List String := ["היכי", "דמי", "אילימא", "שאינה", "קשורה", "לו", "כלל", "פשיטא", "דילמא", "נפלה", "ליה", "ואתי", "לאתויי", "אלא", "לאו", "שאינה", "קשורה", "מע\"ש", "מכלל", "דרישא", "שקשורה", "לו", "מע\"ש", "ש\"מ"]
def paragraph3 : List String := ["תניא", "נמי", "הכי", "חמור", "יוצא", "במרדעת", "בזמן", "שקשורה", "לו", "מע\"ש", "ולא", "באוכף", "אע\"פ", "שקשורה", "לו", "מע\"ש", "רבן", "שמעון", "בן", "גמליאל", "אומר", "אף", "באוכף", "בזמן", "שקשורה", "לו", "מע\"ש", "ובלבד", "שלא", "יקשור", "לו", "מסריכן", "ובלבד", "שלא", "יפשול", "לו", "רצועה", "תחת", "זנבו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev donkeyMayGoOut (saddlecloth tiedBefore rsbgView : Bool) : Bool := tiedBefore && (saddlecloth || rsbgView)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 7).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 62).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 3).take 4 = ["והוא", "שקשורה", "לו", "מע\"ש"]) ∧
    (donkeyMayGoOut true true r = true ∧ donkeyMayGoOut true false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 62).take 7 = ["רבן", "שמעון", "בן", "גמליאל", "אומר", "אף", "באוכף"]) ∧
    (donkeyMayGoOut false true true = true ∧ donkeyMayGoOut false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SaddleclothAndSaddleOnShabbat
