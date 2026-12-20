import VerifiedTalmud.Catalog
/-! 12a:19. Rabbi Meir and Rabbi Yehuda give different readings of the preceding description of Moses. Map both labels to the same child hidden by Yokheved. This preserves the disagreement about the name. In the account, a report of a birth alone does not provide the audible response. The explanation adds both the other child’s sound and the answering cry. Treat this as a narrative sequence. -/
namespace Talmud.ConcealmentAndTheReplyOfTheInfant
open Catalog

def words : List String := ["(שמות", "ב,", "ג)", "ולא", "יכלה", "עוד", "הצפינו", "אמאי", "תצפניה", "ותיזיל", "אלא", "כל", "היכא", "דהוו", "שמעי", "מצראי", "דמתיליד", "ינוקא", "ממטו", "ינוקא", "התם", "כי", "היכי", "דלישמעינהו", "ומעוי", "(בהדיהו)", "דכתיב", "(שיר", "השירים", "ב,", "טו)", "אחזו", "לנו", "שועלים", "שועלים", "קטנים", "וגו'"]
def context12ap17 : List String := ["(שמות", "ב,", "ב)", "ותרא", "אותו", "כי", "טוב", "הוא", "תניא", "ר\"מ", "אומר", "טוב", "שמו", "ר'", "יהודה", "אומר", "טוביה", "שמו", "רבי", "נחמיה", "אומר", "הגון", "לנביאות", "אחרים", "אומרים", "נולד", "כשהוא", "מהול", "וחכמים", "אומרים", "בשעה", "שנולד", "משה", "נתמלא", "הבית", "כולו", "אור", "כתיב", "הכא", "ותרא", "אותו", "כי", "טוב", "הוא", "וכתיב", "התם", "(בראשית", "א,", "ד)", "וירא", "אלהים", "את", "האור", "כי", "טוב"]
def context12ap14 : List String := ["את", "בת", "לוי", "אפשר", "בת", "מאה", "ושלשים", "שנה", "הויא", "וקרי", "לה", "בת", "דא\"ר", "חמא", "בר'", "חנינא", "זו", "יוכבד", "שהורתה", "בדרך", "ולידתה", "בין", "החומות", "שנאמר", "(במדבר", "כו,", "נט)", "אשר", "ילדה", "אותה", "ללוי", "במצרים"]
def context12ap18 : List String := ["(שמות", "ב,", "ב)", "ותצפנהו", "שלשה", "ירחים", "דלא", "מנו", "מצרים", "אלא", "משעה", "דאהדרה", "והיא", "הות", "מיעברא", "ביה", "תלתא", "ירחי", "מעיקרא"]


def nameReadings := ["טוב","טוביה"]
def heard (report otherChild answer : Bool) := report && otherChild && answer

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((context12ap17.drop 30).take 3 = ["בשעה", "שנולד", "משה"]) else
  if p = «yokheved» then decide ((context12ap14.drop 16).take 2 = ["זו", "יוכבד"]) else
  if p = «rabbi-meir» then decide ((context12ap17.drop 9).take 4 = ["ר\"מ", "אומר", "טוב", "שמו"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context12ap17.drop 14).take 4 = ["יהודה", "אומר", "טוביה", "שמו"]) else
  false

theorem twoReadingsOneChild :
    (inPassage «moses» = true ∧
     inPassage «yokheved» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context12ap18.drop 3).take 3 = ["ותצפנהו", "שלשה", "ירחים"] ∧
     (words.drop 3).take 4 = ["ולא", "יכלה", "עוד", "הצפינו"]) ∧
    (nameReadings.Nodup ∧ nameReadings.length = 2 ∧ (nameReadings.map (fun _ => «moses»)).eraseDups = [«moses»]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem changedPremise (r c a : Bool) :
    (inPassage «moses» = true ∧
     inPassage «yokheved» = true ∧
     (words.drop 7).take 3 = ["אמאי", "תצפניה", "ותיזיל"] ∧
     (words.drop 21).take 5 = ["כי", "היכי", "דלישמעינהו", "ומעוי", "(בהדיהו)"]) ∧
    (heard r c a ≠ heard r c false ↔ r = true ∧ c = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> cases a <;> decide

end Talmud.ConcealmentAndTheReplyOfTheInfant
