import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PerpetuityTest
open Catalog
set_option autoImplicit false

/- The locative and temporal expressions are distinct flags.
   "Permanent" represents the proposed strong reading only. -/
def test (p : Person) (there temporalMarker permanent : Prop) :=
  p = «ulla» ∧ (there ∧ temporalMarker → permanent)

def attribution2 : List String := ["אמר", "ליה", "רבה", "לעולא", "מאי", "משמע", "דכתיב", "(מלכים", "א", "ח,", "ח)", "ויהיו", "שם", "עד", "היום", "הזה", "וכל", "היכא", "דכתיב", "עד", "היום", "הזה", "לעולם", "הוא", "והכתיב", "(שופטים", "א,", "כא)", "ואת", "היבוסי", "יושב", "ירושלם", "לא", "הורישו", "בני", "בנימין", "וישב", "היבוסי", "את", "בני", "בנימין", "בירושלם", "עד", "היום", "הזה", "הכי", "נמי", "דלא", "גלו"]
def attribution3 : List String := ["והתניא", "ר'", "יהודה", "אומר", "חמשים", "ושתים", "שנה", "לא", "עבר", "איש", "ביהודה", "שנאמר", "(ירמיהו", "ט,", "ט)", "על", "ההרים", "אשא", "בכי", "ונהי", "ועל", "נאות", "מדבר", "קינה", "כי", "נצתו", "מבלי", "איש", "עובר", "ולא", "שמעו", "קול", "מקנה", "מעוף", "השמים", "ועד", "בהמה", "נדדו", "הלכו", "בהמה", "בגימטריא", "חמשין", "ושתים", "הוו"]
def attribution4 : List String := ["ותניא", "ר'", "יוסי", "אומר", "שבע", "שנים", "נתקיימה", "גפרית", "ומלח", "בארץ", "ישראל", "ואמר", "רבי", "יוחנן", "מאי", "טעמא", "דרבי", "יוסי", "אתיא", "ברית", "ברית", "כתיב", "הכא", "(דניאל", "ט,", "כז)", "והגביר", "ברית", "לרבים", "שבוע", "אחד", "וכתיב", "התם", "(דברים", "כט,", "כד)", "ואמרו", "על", "אשר", "עזבו", "את", "ברית", "ה'", "אלהי", "אבותם"]
def attribution5 : List String := ["אמר", "ליה", "הכא", "כתיב", "שם", "התם", "לא", "כתיב", "שם", "וכל", "היכא", "דכתיב", "שם", "לעולם", "הוא", "מיתיבי", "(דברי", "הימים", "א", "ד,", "מב)", "ומהם", "מן", "בני", "שמעון", "הלכו", "להר", "שעיר", "אנשים", "חמש", "מאות", "ופלטיה", "ונעריה", "ורפיה", "ועוזיאל", "בני", "ישעי", "בראשם", "ויכו", "את", "שארית", "הפליטה", "לעמלק", "וישבו", "שם", "עד", "היום", "הזה"]
def attribution6 : List String := ["וכבר", "עלה", "סנחריב", "מלך", "אשור", "ובלבל", "כל", "הארצות", "שנאמר", "(ישעיהו", "י,", "יג)", "ואסיר", "גבולות", "עמים", "ועתודותיהם", "שושתי", "תיובתא"]

def participant (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((attribution2.drop 2).take 1 = ["רבה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution3.drop 1).take 2 = ["ר'", "יהודה"]) else
  if p = «jeremiah» then decide ((attribution3.drop 12).take 1 = ["(ירמיהו"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((attribution4.drop 1).take 2 = ["ר'", "יוסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution4.drop 12).take 2 = ["רבי", "יוחנן"]) else
  if p = «daniel» then decide ((attribution4.drop 23).take 1 = ["(דניאל"]) else
  if p = «simeon» then decide ((attribution5.drop 23).take 2 = ["בני", "שמעון"]) else
  if p = «pelatiah-son-of-ishi» then decide ((attribution5.drop 31).take 1 = ["ופלטיה"]) else
  if p = «neariah-son-of-ishi» then decide ((attribution5.drop 32).take 1 = ["ונעריה"]) else
  if p = «rephaiah-son-of-ishi» then decide ((attribution5.drop 33).take 1 = ["ורפיה"]) else
  if p = «uzziel» then decide ((attribution5.drop 34).take 1 = ["ועוזיאל"]) else
  if p = «ishi-of-simeon» then decide ((attribution5.drop 35).take 2 = ["בני", "ישעי"]) else
  if p = «sennacherib» then decide ((attribution6.drop 2).take 1 = ["סנחריב"]) else
  if p = «isaiah» then decide ((attribution6.drop 9).take 1 = ["(ישעיהו"]) else
  false

theorem weakening (s u p : Prop) (allUses : u → p) : (participant «rabbah-b-nachmani» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «jeremiah» = true ∧
     participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «daniel» = true) ∧
    (test «ulla» s u p) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl,fun h => allUses h.2⟩

theorem first_objection (s : Prop) :
    (participant «rabbah-b-nachmani» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «jeremiah» = true ∧
     participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «daniel» = true) ∧
    (test «ulla» s True False ↔ ¬s) := by
  refine ⟨by decide, ?_⟩
  simp [test]

theorem final_objection (s u p : Prop) (h : test «ulla» s u p)
    (locative : s) (temporal : u) (dispersed : ¬p) : (participant «simeon» = true ∧
     participant «pelatiah-son-of-ishi» = true ∧
     participant «neariah-son-of-ishi» = true ∧
     participant «rephaiah-son-of-ishi» = true ∧
     participant «uzziel» = true ∧
     participant «ishi-of-simeon» = true ∧
     participant «sennacherib» = true ∧
     participant «isaiah» = true) ∧
    (False) := by
  refine ⟨by decide, ?_⟩
  exact dispersed (h.2 ⟨locative,temporal⟩)

end Talmud.PerpetuityTest
