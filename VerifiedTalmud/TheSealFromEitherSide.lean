import VerifiedTalmud.Catalog
/-! 69b:5–6, 69b:9–10. Rabba bar bar Ḥana reports Rabbi Yoḥanan on lime and clay. Rabban Shimon ben Gamliel’s challenge distinguishes the visible underside of a lime repair from its upper face. For clay both show it. The open flask on the sideboard differs from the table flask until permission to pour is given. For sealed jars this same teaching specifies opening, resealing and drying, the point relevant to the attribution to Rabban Shimon ben Gamliel. -/
namespace Talmud.TheSealFromEitherSide
open Catalog

def paragraph5 : List String := ["מיתיבי", "ארשב\"ג", "לחכמים", "והלא", "סתומו", "ניכר", "בין", "מלמעלה", "ובין", "מלמטה"]
def paragraph6 : List String := ["אי", "אמרת", "בשלמא", "בשל", "טיט", "מחלוקת", "היינו", "דקתני", "סתומו", "ניכר", "בין", "מלמעלה", "ובין", "מלמטה", "אלא", "אי", "אמרת", "בשל", "סיד", "מחלוקת", "בשלמא", "למטה", "ידיע", "אלא", "למעלה", "הא", "לא", "ידיע"]
def paragraph9 : List String := ["דתנן", "היה", "אוכל", "על", "השולחן", "עמו", "והניח", "לגין", "על", "השולחן", "לגין", "על", "הדולבקי", "והניח", "ויצא", "מה", "שעל", "השולחן", "אסור", "מה", "שעל", "הדולבקי", "מותר", "ואם", "אמר", "לו", "הוי", "מזוג", "ושותה", "אף", "שעל", "הדולבקי", "אסור", "חביות", "פתוחות", "אסורות", "סתומות", "מותרות", "כדי", "שיפתח", "ויגוף", "ותיגוב"]
def paragraph10 : List String := ["פשיטא", "מהו", "דתימא", "כולה", "רשב\"ג", "קתני", "לה", "קמ\"ל"]
def context69bp4 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "מחלוקת", "בשל", "סיד", "אבל", "בשל", "טיט", "דברי", "הכל", "כדי", "שיפתח", "ויגוף", "ויגוב"]
def context69bp8 : List String := ["אמר", "רבא", "הלכה", "כרשב\"ג", "הואיל", "ותנן", "סתמא", "כוותיה"]
def context69bp7 : List String := ["רבן", "שמעון", "בן", "גמליאל", "הוא", "דלא'", "ידע", "מאי", "קאמרי", "רבנן", "וה\"ק", "להו", "אי", "בשל", "טיט", "קאמריתו", "סתומו", "ניכר", "בין", "מלמעלה", "ובין", "מלמטה", "ואי", "בשל", "סיד", "קאמריתו", "נהי", "דלמעלה", "לא", "ידיע", "למטה", "מיהא", "ידיע", "ורבנן", "כיון", "דמלמעלה", "לא", "ידיע", "לא", "מסיק", "אדעתיה", "דאפיך", "וחזי", "ליה", "אי", "נמי", "זימנין", "דחלים"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph9 ++ paragraph10

def detectable (clay checkBelow : Bool) := clay || checkBelow
def concern (table toldToPour : Bool) := table || toldToPour

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 1).take 1 = ["ארשב\"ג"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((context69bp4.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context69bp4.drop 6).take 1 = ["יוחנן"]) else
  if p = «rava» then decide ((context69bp8.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem sides (clay : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context69bp7.drop 26).take 7 = ["נהי", "דלמעלה", "לא", "ידיע", "למטה", "מיהא", "ידיע"] ∧
     (words.drop 4).take 6 = ["סתומו", "ניכר", "בין", "מלמעלה", "ובין", "מלמטה"] ∧
     (words.drop 30).take 8 = ["בשלמא", "למטה", "ידיע", "אלא", "למעלה", "הא", "לא", "ידיע"]) ∧
    (detectable clay true ≠ detectable clay false ↔ clay = false) := by
  refine ⟨by decide, ?_⟩
  cases clay <;> decide

theorem anonymous (permission : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 53).take 8 = ["מה", "שעל", "השולחן", "אסור", "מה", "שעל", "הדולבקי", "מותר"] ∧
     (words.drop 74).take 6 = ["סתומות", "מותרות", "כדי", "שיפתח", "ויגוף", "ותיגוב"] ∧
     (words.drop 81).take 6 = ["מהו", "דתימא", "כולה", "רשב\"ג", "קתני", "לה"]) ∧
    (concern true permission ≠ concern false permission ↔ permission = false) := by
  refine ⟨by decide, ?_⟩
  cases permission <;> decide

end Talmud.TheSealFromEitherSide
