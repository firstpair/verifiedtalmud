import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 51b:3, 51b:4. Combine the visual instruction and Rav Asi’s rule about conversation into a two-condition practice. Keeping silent satisfies the combined test precisely when the gaze is directed at the cup. This concerns observance of the precautions. Contrast sending to the household with Ulla’s appeal to Rabbi Yoḥanan about blessing through the husband. In this comparison the husband has received the cup. Even if direct delivery is omitted the second account retains a channel. No prediction of the blessing follows. -/
namespace Talmud.TheCupAndTheHousehold
open Catalog

def paragraph3 : List String := ["ונותן", "עיניו", "בו", "כי", "היכי", "דלא", "ניסח", "דעתיה", "מיניה"]
def paragraph4 : List String := ["ומשגרו", "לאנשי", "ביתו", "במתנה", "כי", "היכי", "דתתברך", "דביתהו"]
def context51bp5 : List String := ["עולא", "אקלע", "לבי", "רב", "נחמן", "כריך", "ריפתא", "בריך", "ברכת", "מזונא", "יהב", "ליה", "כסא", "דברכתא", "לרב", "נחמן", "אמר", "ליה", "רב", "נחמן", "לישדר", "מר", "כסא", "דברכתא", "לילתא", "אמר", "ליה", "הכי", "אמר", "רבי", "יוחנן", "אין", "פרי", "בטנה", "של", "אשה", "מתברך", "אלא", "מפרי", "בטנו", "של", "איש", "שנאמר", "(דברים", "ז,", "יג)", "וברך", "פרי", "בטנך", "פרי", "בטנה", "לא", "נאמר", "אלא", "פרי", "בטנך"]
def context51bp7 : List String := ["אדהכי", "שמעה", "ילתא", "קמה", "בזיהרא", "ועלתה", "לבי", "חמרא", "ותברא", "ארבע", "מאה", "דני", "דחמרא", "אמר", "ליה", "רב", "נחמן", "נשדר", "לה", "מר", "כסא", "אחרינא", "שלח", "לה", "כל", "האי", "נבגא", "דברכתא", "היא", "שלחה", "ליה", "ממהדורי", "מילי", "ומסמרטוטי", "כלמי"]
def context51bp8 : List String := ["אמר", "רב", "אסי", "אין", "מסיחין", "על", "כוס", "של", "ברכה", "ואמר", "רב", "אסי", "אין", "מברכין", "על", "כוס", "של", "פורענות", "מאי", "כוס", "של", "פורענות", "אמר", "רב", "נחמן", "בר", "יצחק", "כוס", "שני", "תניא", "נמי", "הכי", "השותה", "כפלים", "לא", "יברך", "משום", "שנאמר", "(עמוס", "ד,", "יב)", "הכון", "לקראת", "אלהיך", "ישראל", "והאי", "לא", "מתקן"]
def words : List String := paragraph3 ++ paragraph4

def attended (looks talks : Bool) := looks && !talks
def conveyed (sends husband indirect : Bool) := if indirect then husband else sends

def inPassage (p : Person) : Bool :=
  if p = «yalta» then decide ((context51bp5.drop 24).take 1 = ["לילתא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context51bp5.drop 3).take 2 = ["רב", "נחמן"]) else
  if p = «ulla» then decide ((context51bp5.drop 0).take 1 = ["עולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context51bp5.drop 29).take 2 = ["רבי", "יוחנן"]) else
  if p = «rav-asi-unspecified-bavli» then decide ((context51bp8.drop 1).take 6 = ["רב", "אסי", "אין", "מסיחין", "על", "כוס"]) else
  false

theorem attention (gaze : Bool) :
    (inPassage «rav-asi-unspecified-bavli» = true ∧
     (words.drop 3).take 6 = ["כי", "היכי", "דלא", "ניסח", "דעתיה", "מיניה"]) ∧
    (attended gaze false = gaze ∧ attended gaze true = false) := by
  refine ⟨by decide, ?_⟩
  cases gaze <;> decide

theorem recipient (send : Bool) :
    (inPassage «yalta» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context51bp7.drop 8).take 5 = ["ותברא", "ארבע", "מאה", "דני", "דחמרא"] ∧
     (words.drop 13).take 4 = ["כי", "היכי", "דתתברך", "דביתהו"]) ∧
    (conveyed send true true = true ∧ (conveyed send true true ≠ conveyed send true false ↔ send = false)) := by
  refine ⟨by decide, ?_⟩
  cases send <;> decide

end Talmud.TheCupAndTheHousehold
