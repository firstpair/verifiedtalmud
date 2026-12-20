import VerifiedTalmud.Catalog
import VerifiedTalmud.UnassignedSides
import VerifiedTalmud.LastInCreationFirstInPunishment
/-! 61a:6, 61a:11, 61a:25. Use the following disagreement as formalized in UnassignedSides. Both ways of allocating the two positions to Rav and Shmuel satisfy the report. Neither agreement on face nor agreement on tail does. Rabbi Yehuda HaNasi contrasts Moses addressing Aaron, Elazar, then Itamar with the curse proceeding from serpent to Eve to Adam. Thus the first human is last in the latter sequence. Use the flood ordering of humans before animals for the first position in the punishment model, with a nonzero last rank. Restrict Rabbi Yoḥanan’s last comparison to a congregation at prayer. The next paragraph removes the concern in four circumstances, including another entrance. Derive the exact conjunction remaining. -/
namespace Talmud.FaceTailAndTheOrderOfTheFlood
open Catalog

def paragraph6 : List String := ["(בראשית", "ב,", "כב)", "ויבן", "ה'", "אלהים", "את", "הצלע"]
def paragraph11 : List String := ["אלא", "פורענות", "דמבול", "דכתיב", "(בראשית", "ז,", "כג)", "וימח", "את", "כל", "היקום", "אשר", "על", "פני", "האדמה", "מאדם", "ועד", "בהמה", "ברישא", "אדם", "והדר", "בהמה"]
def paragraph25 : List String := ["א\"ר", "יוחנן", "אחורי", "ארי", "ולא", "אחורי", "אשה", "אחורי", "אשה", "ולא", "אחורי", "עכו\"ם", "אחורי", "עכו\"ם", "ולא", "אחורי", "בהכ\"נ", "בשעה", "שהצבור", "מתפללין"]
def context61ap7 : List String := ["רב", "ושמואל", "חד", "אמר", "פרצוף", "וחד", "אמר", "זנב"]
def context61ap8 : List String := ["בשלמא", "למאן", "דאמר", "פרצוף", "היינו", "דכתיב", "אחור", "וקדם", "צרתני", "אלא", "למאן", "דאמר", "זנב", "מאי", "אחור", "וקדם", "צרתני", "כדרבי", "אמי", "דאמר", "ר'", "אמי", "אחור", "למעשה", "בראשית", "וקדם", "לפורענות"]
def context61ap10 : List String := ["בגדולה", "מתחילין", "מן", "הגדול", "דכתיב", "(ויקרא", "י,", "יב)", "וידבר", "משה", "אל", "אהרן", "ואל", "אלעזר", "ואל", "איתמר", "בניו", "הנותרים", "קחו", "וגו'", "בקללה", "מתחילין", "מן", "הקטן", "בתחלה", "נתקלל", "נחש", "ולבסוף", "נתקללה", "חוה", "ולבסוף", "נתקלל", "אדם"]
def context61ap9 : List String := ["בשלמא", "אחור", "למעשה", "בראשית", "דלא", "אברי", "עד", "מעלי", "שבתא", "אלא", "וקדם", "לפורענות", "פורענות", "דמאי", "אילימא", "פורענות", "דנחש", "והתניא", "רבי", "אומר", "בגדולה", "מתחילין", "מן", "הגדול", "ובקללה", "מתחילין", "מן", "הקטן"]
def context61ap26 : List String := ["ולא", "אמרן", "אלא", "דלא", "דרי", "מידי", "ואי", "דרי", "מידי", "לית", "לן", "בה", "ולא", "אמרן", "אלא", "דליכא", "פתחא", "אחרינא", "ואי", "איכא", "פתחא", "אחרינא", "לית", "לן", "בה", "ולא", "אמרן", "אלא", "דלא", "רכיב", "חמרא", "אבל", "רכיב", "חמרא", "לית", "לן", "בה", "ולא", "אמרן", "אלא", "דלא", "מנח", "תפילין", "אבל", "מנח", "תפילין", "לית", "לן", "בה:"]
def words : List String := paragraph6 ++ paragraph11 ++ paragraph25

def censured (carrying otherDoor riding tefillin : Bool) := !(carrying || otherDoor || riding || tefillin)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context61ap7.drop 1).take 1 = ["ושמואל"]) else
  if p = «rav» then decide ((context61ap7.drop 0).take 1 = ["רב"]) else
  if p = «rabbi-ammi» then decide ((context61ap8.drop 18).take 1 = ["אמי"]) else
  if p = «adam» then decide ((context61ap10.drop 32).take 1 = ["אדם"]) else
  if p = «eve» then decide ((context61ap10.drop 29).take 1 = ["חוה"]) else
  if p = «moses» then decide ((context61ap10.drop 9).take 1 = ["משה"]) else
  if p = «aaron» then decide ((context61ap10.drop 11).take 1 = ["אהרן"]) else
  if p = «elazar» then decide ((context61ap10.drop 13).take 1 = ["אלעזר"]) else
  if p = «itamar» then decide ((context61ap10.drop 15).take 1 = ["איתמר"]) else
  if p = «rabi» then decide ((context61ap9.drop 18).take 1 = ["רבי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 1 = ["יוחנן"]) else
  false

theorem bothAssignments :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 5 = ["ויבן", "ה'", "אלהים", "את", "הצלע"]) ∧
    (UnassignedSides.report «rav» True False ∧ UnassignedSides.report «rav» False True ∧ ¬UnassignedSides.report «rav» True True ∧ ¬UnassignedSides.report «rav» False False) := by
  refine ⟨by decide, ?_⟩
  simp [UnassignedSides.report]

theorem contrast (last : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «adam» = true ∧
     inPassage «eve» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     inPassage «elazar» = true ∧
     inPassage «itamar» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 9).take 2 = ["פורענות", "דמבול"] ∧
     (words.drop 26).take 4 = ["ברישא", "אדם", "והדר", "בהמה"]) ∧
    (0 < last → LastInCreationFirstInPunishment.position141 last true < LastInCreationFirstInPunishment.position141 last false ∧ LastInCreationFirstInPunishment.position141 last true ≠ 2) := by
  refine ⟨by decide, ?_⟩
  simp [LastInCreationFirstInPunishment.position141]

theorem qualification (a b c d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context61ap26.drop 18).take 7 = ["ואי", "איכא", "פתחא", "אחרינא", "לית", "לן", "בה"] ∧
     (context61ap26.drop 43).take 6 = ["אבל", "מנח", "תפילין", "לית", "לן", "בה:"] ∧
     (words.drop 44).take 6 = ["ולא", "אחורי", "בהכ\"נ", "בשעה", "שהצבור", "מתפללין"]) ∧
    (censured a b c d = true ↔ a = false ∧ b = false ∧ c = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Talmud.FaceTailAndTheOrderOfTheFlood
