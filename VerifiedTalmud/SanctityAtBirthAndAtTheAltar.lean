import VerifiedTalmud.Catalog
/-! 90a:6, 90a:7, 90a:18. After the proposal associated with Rabbi Yehuda, the Gemara tries a firstborn whose sanctity begins with birth. Assume the sinew prohibition begins with formation or at birth. Either way sanctity cannot predate it. Assume formation strictly precedes birth. Depending on whether the fetal prohibition applies, the rule concerning the sinew has either strict priority or simultaneous onset. This is a consequence of the suggested timing theory. In Rav Naḥman bar Yitzḥak’s reading of Rabbi Ḥiyya bar Yosef and Rabbi Yoḥanan, the question concerns bringing it up. Hold the ordinary permitted attachments fixed. The inclusion makes a difference only for an attached item otherwise excluded, the sinew in the answer. -/
namespace Talmud.SanctityAtBirthAndAtTheAltar
open Catalog

def paragraph6 : List String := ["אלא", "הכא", "במבכרת", "עסקינן", "דברחם", "קדוש"]
def paragraph7 : List String := ["ואי", "בעית", "אימא", "ולדות", "קדשים", "בהווייתן", "הן", "קדושים"]
def paragraph18 : List String := ["ורבי", "מחוברין", "דהיתירא"]
def context90ap3 : List String := ["מאן", "שמעת", "ליה", "האי", "סברא", "ר'", "יהודה", "והא", "מתניתין", "דלא", "כרבי", "יהודה", "דקתני", "נוהג", "בבהמה", "ובחיה", "בירך", "של", "ימין", "ובירך", "של", "שמאל"]
def context90ap11 : List String := ["רב", "נחמן", "בר", "יצחק", "אמר", "להעלותו", "פליגי", "דתניא", "(ויקרא", "א,", "ט)", "והקטיר", "הכהן", "את", "הכל", "המזבחה", "לרבות", "העצמות", "והגידין", "והקרנים", "והטלפים"]
def context90ap8 : List String := ["אמר", "רבי", "חייא", "בר", "יוסף", "לא", "שנו", "אלא", "קדשים", "הנאכלין", "אבל", "קדשים", "שאינן", "נאכלין", "אין", "איסור", "גיד", "נוהג", "בהן", "ורבי", "יוחנן", "אמר", "אחד", "קדשים", "הנאכלין", "ואחד", "קדשים", "שאין", "נאכלין", "איסור", "גיד", "נוהג", "בהן"]
def context90bp1 : List String := ["לא", "איצטריך", "קרא", "לרבויי", "כי", "איצטריך", "קרא", "לגיד", "הנשה", "במחובר"]
def context90ap16 : List String := ["רבי", "אומר", "כתוב", "אחד", "אומר", "והקטיר", "הכהן", "את", "הכל", "ריבה", "וכתוב", "אחד", "אומר", "ועשית", "עולותיך", "הבשר", "והדם", "מיעט", "הא", "כיצד", "מחוברין", "יעלו", "פרשו", "אפילו", "בראשו", "של", "מזבח", "ירדו"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph18

def onset (born formation : Nat) (inWomb : Bool) := if inWomb then formation else born
def onAltar (attached unrestricted extra : Bool) := attached && (unrestricted || extra)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context90ap3.drop 6).take 1 = ["יהודה"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((context90ap11.drop 0).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rabi» then decide ((words.drop 14).take 1 = ["ורבי"]) else
  if p = «rav-hiyya-b-yosef» then decide ((context90ap8.drop 2).take 3 = ["חייא", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context90ap8.drop 20).take 1 = ["יוחנן"]) else
  false

theorem firstborn (formation birth : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 4 = ["במבכרת", "עסקינן", "דברחם", "קדוש"]) ∧
    (formation ≤ birth → (onset birth formation true ≤ birth ∧ onset birth formation false ≤ birth)) := by
  refine ⟨by decide, ?_⟩
  simp [onset]

theorem alternative (formation birth : Nat) (prenatal : Bool) :
    ((words.drop 9).take 5 = ["ולדות", "קדשים", "בהווייתן", "הן", "קדושים"]) ∧
    (formation < birth → ((onset birth formation prenatal < birth ↔ prenatal = true) ∧ (onset birth formation prenatal = birth ↔ prenatal = false))) := by
  refine ⟨by decide, ?_⟩
  cases prenatal <;> simp [onset] <;> omega

theorem attachment (attached permitted : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     (context90bp1.drop 4).take 6 = ["כי", "איצטריך", "קרא", "לגיד", "הנשה", "במחובר"] ∧
     (context90ap16.drop 20).take 8 = ["מחוברין", "יעלו", "פרשו", "אפילו", "בראשו", "של", "מזבח", "ירדו"] ∧
     (words.drop 14).take 3 = ["ורבי", "מחוברין", "דהיתירא"]) ∧
    (onAltar attached permitted true ≠ onAltar attached permitted false ↔ attached = true ∧ permitted = false) := by
  refine ⟨by decide, ?_⟩
  cases attached <;> cases permitted <;> decide

end Talmud.SanctityAtBirthAndAtTheAltar
