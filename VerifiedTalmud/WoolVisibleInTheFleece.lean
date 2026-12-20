import VerifiedTalmud.Catalog
/-! 26a:12, 26a:13. In Rava’s account Rabbi Yehuda and Rabbi Yosei disagree about where the dispute lies. After eliminating Rabbi Yosei’s account, Rav Naḥman bar Yitzḥak tests Rabbi Yehuda’s. On death neither side would distinguish visible from detached wool. Under Rabbi Yehuda’s distribution Akavya permits both after slaughter. Only the Sages after slaughter reproduce the observed pair, supporting Rav Naḥman’s ruling via Rav Naḥman bar Yitzḥak’s argument. -/
namespace Talmud.WoolVisibleInTheFleece
open Catalog

def paragraph12 : List String := ["אלא", "פשיטא", "ר'", "יהודה", "ובמאי", "אילימא", "במת", "בין", "לעקביא", "בין", "לרבנן", "אידי", "ואידי", "מיסר", "אסרי"]
def paragraph13 : List String := ["אלא", "לאו", "בשחטה", "ואי", "עקביא", "אידי", "ואידי", "משרא", "שרי", "אלא", "לאו", "רבנן", "היא", "וש\"מ", "בשחטו", "פליגי", "ש\"מ"]
def context26ap9 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "מתניתין", "נמי", "דיקא", "דתנן", "צמר", "המדולדל", "בבכור", "את", "שנראה", "עם", "הגיזה", "מותר", "ואת", "שאינו", "נראה", "אסור"]
def context26ap8 : List String := ["אמר", "רב", "נחמן", "הלכה", "כרבי", "יהודה", "הואיל", "ותנן", "בבחירתא", "כוותיה", "דתנן", "שער", "בכור", "בעל", "מום", "שנשר", "והניחו", "בחלון", "ואחר", "כך", "שחטו", "עקביא", "בן", "מהללאל", "מתיר", "וחכמים", "אוסרין"]
def context26ap10 : List String := ["מני", "אילימא", "ר'", "יוסי", "ובמאי", "אילימא", "בשחטו", "בין", "עקביא", "בין", "רבנן", "אידי", "ואידי", "משרא", "שרי"]
def context26ap6 : List String := ["אמר", "רבא", "לא", "דכולי", "עלמא", "אי", "התירו", "מומחה", "אין", "אי", "לא", "התירו", "לא", "ושלש", "מחלוקת", "בדבר", "דת\"ק", "סבר", "פליגי", "במת", "והוא", "הדין", "לשחטו", "והאי", "דקמיפלגי", "במת", "להודיעך", "כחו", "דעקביא"]
def words : List String := paragraph12 ++ paragraph13

def allowed (slaughter akavya visible : Bool) := slaughter && (akavya || visible)
def fits (slaughter akavya : Bool) := allowed slaughter akavya true && !allowed slaughter akavya false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 1 = ["יהודה"]) else
  if p = «akavyah-b-mahalalel» then decide ((words.drop 8).take 1 = ["לעקביא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((context26ap9.drop 1).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context26ap8.drop 0).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context26ap10.drop 3).take 1 = ["יוסי"]) else
  if p = «rava» then decide ((context26ap6.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem death (side visible : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (context26ap9.drop 12).take 9 = ["את", "שנראה", "עם", "הגיזה", "מותר", "ואת", "שאינו", "נראה", "אסור"] ∧
     (words.drop 0).take 4 = ["אלא", "פשיטא", "ר'", "יהודה"] ∧
     (words.drop 6).take 9 = ["במת", "בין", "לעקביא", "בין", "לרבנן", "אידי", "ואידי", "מיסר", "אסרי"]) ∧
    (allowed false side visible = false ∧ fits false side = false) := by
  refine ⟨by decide, ?_⟩
  cases side <;> cases visible <;> decide

theorem selection (slaughter akavya : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «akavyah-b-mahalalel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (context26ap9.drop 12).take 9 = ["את", "שנראה", "עם", "הגיזה", "מותר", "ואת", "שאינו", "נראה", "אסור"] ∧
     (words.drop 18).take 6 = ["ואי", "עקביא", "אידי", "ואידי", "משרא", "שרי"] ∧
     (words.drop 24).take 7 = ["אלא", "לאו", "רבנן", "היא", "וש\"מ", "בשחטו", "פליגי"]) ∧
    (fits slaughter akavya = true ↔ slaughter = true ∧ akavya = false) := by
  refine ⟨by decide, ?_⟩
  cases slaughter <;> cases akavya <;> decide

end Talmud.WoolVisibleInTheFleece
