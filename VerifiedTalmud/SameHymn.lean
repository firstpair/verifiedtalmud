import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.SongAccounts
/-! 108a:4 and 92b:3. The closing punctuation in 108a differs. Compare the text of the quotation, not the speakers’ general positions. The Hebrew word for the underworld in this verse is not a king’s name. -/
namespace Talmud.SameHymn
open Catalog

def ending : List String := ["ה'", "ממית", "ומחיה", "מוריד", "שאול", "ויעל:"]

def unpunctuate (w : String) := w.toList.filter (· != ':')
def source108a4 : List String := ["עדת", "קרח", "אינה", "עתידה", "לעלות", "שנאמר", "(במדבר", "טז,", "לג)", "ותכס", "עליהם", "הארץ", "בעולם", "הזה", "ויאבדו", "מתוך", "הקהל", "לעולם", "הבא", "דברי", "ר\"ע", "ר\"א", "אומר", "עליהם", "הוא", "אומר", "(שמואל", "א", "ב,", "ו)", "ה'", "ממית", "ומחיה", "מוריד", "שאול", "ויעל:"]
def source92b3 : List String := ["דתניא", "ר\"א", "אומר", "מתים", "שהחיה", "יחזקאל", "עמדו", "על", "רגליהם", "ואמרו", "שירה", "ומתו", "מה", "שירה", "אמרו", "ה'", "ממית", "בצדק", "ומחיה", "ברחמים", "ר'", "יהושע", "אומר", "שירה", "זו", "אמרו", "(שמואל", "א", "ב,", "ו)", "ה'", "ממית", "ומחיה", "מוריד", "שאול", "ויעל", "ר'", "יהודה", "אומר", "אמת", "משל", "היה"]
def evidencerawDifference (p : Person) : Bool :=
  if p = «korach» then decide ((source108a4.drop 1).take 1 = ["קרח"]) else
  if p = «rabbi-akiva» then decide ((source108a4.drop 20).take 1 = ["ר\"ע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((source108a4.drop 21).take 1 = ["ר\"א"]) else
  if p = «ezekiel» then decide ((source92b3.drop 5).take 1 = ["יחזקאל"]) else
  false

def evidencereuse (p : Person) : Bool :=
  if p = «korach» then decide ((source108a4.drop 1).take 1 = ["קרח"]) else
  if p = «rabbi-akiva» then decide ((source108a4.drop 20).take 1 = ["ר\"ע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((source108a4.drop 21).take 1 = ["ר\"א"]) else
  if p = «ezekiel» then decide ((source92b3.drop 5).take 1 = ["יחזקאל"]) else
  false

def evidenceselect (p : Person) : Bool :=
  if p = «korach» then decide ((source108a4.drop 1).take 1 = ["קרח"]) else
  if p = «rabbi-akiva» then decide ((source108a4.drop 20).take 1 = ["ר\"ע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((source108a4.drop 21).take 1 = ["ר\"א"]) else
  if p = «ezekiel» then decide ((source92b3.drop 5).take 1 = ["יחזקאל"]) else
  false

theorem rawDifference :
    (evidencerawDifference «korach» = true ∧ evidencerawDifference «rabbi-akiva» = true ∧ evidencerawDifference «rabbi-eliezer-b-hyrcanus» = true ∧ evidencerawDifference «ezekiel» = true) ∧
    (ending ≠ SongAccounts.song «rabbi-yehoshua-b-hananyah» ∧ ending.take 5 = (SongAccounts.song «rabbi-yehoshua-b-hananyah»).take 5) := by
  refine ⟨by decide, ?_⟩
  decide
theorem reuse :
    (evidencereuse «korach» = true ∧ evidencereuse «rabbi-akiva» = true ∧ evidencereuse «rabbi-eliezer-b-hyrcanus» = true ∧ evidencereuse «ezekiel» = true) ∧
    (ending.map unpunctuate = (SongAccounts.song «rabbi-yehoshua-b-hananyah»).map unpunctuate ∧
    ending.map unpunctuate ≠ (SongAccounts.song «rabbi-eliezer-b-hyrcanus»).map unpunctuate) := by
  refine ⟨by decide, ?_⟩
  decide
theorem select (p : Person) (h : p = «rabbi-eliezer-b-hyrcanus» ∨ p = «rabbi-yehoshua-b-hananyah») :
    (evidenceselect «korach» = true ∧ evidenceselect «rabbi-akiva» = true ∧ evidenceselect «rabbi-eliezer-b-hyrcanus» = true ∧ evidenceselect «ezekiel» = true) ∧
    ((SongAccounts.song p).map unpunctuate = ending.map unpunctuate ↔ p = «rabbi-yehoshua-b-hananyah») := by
  refine ⟨by decide, ?_⟩
  rcases h with rfl|rfl <;> decide

end Talmud.SameHymn
