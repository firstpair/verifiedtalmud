import VerifiedTalmud.Catalog
/-! 25a:9–11, 25a:12, 25a:14. Compare the proposed domestic agent case with the death report. A writing that independently supports the change of status is an additional condition even when reliance on the speaker alone is denied. Test the preliminary inference that she may marry someone else if the report stands. The following objection from Rav Yosef and Rabbi Yehuda’s distinction address the premise of accepting that report. Compare a witness disqualified for robbery under rabbinic law alone with one disqualified by Torah law in testimony about a husband’s death. Hold all other fitness requirements met. -/
namespace Talmud.AnAgentAndAWitnessToDeath
open Catalog

def paragraph9 : List String := ["גמ׳", "טעמא", "דממדינת", "הים", "דעליה", "קסמכינן", "אבל", "מא\"י", "דלאו", "עליה", "קסמכינן", "ישא", "את", "אשתו", "והא"]
def paragraph10 : List String := ["מת", "דלאו", "עליה", "קסמכינן", "דאמר", "מר", "אשה", "דייקא", "ומינסבא", "וקתני", "לא", "ישא", "את", "אשתו"]
def paragraph11 : List String := ["התם", "ליכא", "כתבא", "הכא", "איכא", "כתבא", "דתנן", "מה", "בין", "גט", "למיתה", "שהכתב", "מוכיח:"]
def paragraph12 : List String := ["מת", "הרגתיו", "הרגנוהו", "לא", "ישא", "את", "אשתו:", "הוא", "ניהו", "דלא", "ישא", "את", "אשתו", "הא", "לאחר", "תנשא"]
def paragraph14 : List String := ["וכ\"ת", "שאני", "עדות", "אשה", "דאקילו", "בה", "רבנן", "והא\"ר", "מנשה"]
def context25ap8 : List String := ["מתני׳", "המביא", "גט", "ממדינת", "הים", "ואמר", "בפני", "נכתב", "ובפני", "נחתם", "לא", "ישא", "את", "אשתו", "מת", "הרגתיו", "הרגנוהו", "לא", "ישא", "את", "אשתו", "רבי", "יהודה", "אומר", "הרגתיו", "לא", "תנשא", "אשתו", "הרגנוהו", "תנשא", "אשתו:"]
def context25ap13 : List String := ["והאמר", "רב", "יוסף", "פלוני", "רבעני", "לאונסי", "הוא", "ואחר", "מצטרפין", "להרגו", "לרצוני", "רשע", "הוא", "והתורה", "אמרה", "(שמות", "כג,", "א)", "אל", "תשת", "ידך", "עם", "רשע", "להיות", "עד", "חמס"]
def context25bp1 : List String := ["גזלן", "דדבריהם", "כשר", "לעדות", "אשה", "גזלן", "דדברי", "תורה", "פסול", "לעדות", "אשה", "נימא", "רב", "מנשה", "דאמר", "כר'", "יהודה"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph14

def agentMayMarry (document relies : Bool) := document && !relies
def admissible (rabbinic biblical deathReport : Bool) := !biblical && (!rabbinic || deathReport)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context25ap8.drop 21).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context25ap13.drop 0).take 3 = ["והאמר", "רב", "יוסף"]) else
  if p = «menasheh-(amora)» then decide ((words.drop 66).take 1 = ["מנשה"]) else
  false

theorem documentaryEvidence (r : Bool) :
    ((context25ap8.drop 1).take 4 = ["המביא", "גט", "ממדינת", "הים"] ∧
     (words.drop 6).take 5 = ["אבל", "מא\"י", "דלאו", "עליה", "קסמכינן"] ∧
     (words.drop 21).take 3 = ["אשה", "דייקא", "ומינסבא"] ∧
     (words.drop 29).take 6 = ["התם", "ליכא", "כתבא", "הכא", "איכא", "כתבא"]) ∧
    (agentMayMarry true r ≠ agentMayMarry false r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem distinguishTheSuitor (accepted speaker : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 49).take 9 = ["הוא", "ניהו", "דלא", "ישא", "את", "אשתו", "הא", "לאחר", "תנשא"]) ∧
    ((accepted && !speaker) ≠ accepted ↔ accepted = true ∧ speaker = true) := by
  refine ⟨by decide, ?_⟩
  cases accepted <;> cases speaker <;> decide

theorem limitsOfLenience (r : Bool) :
    (inPassage «menasheh-(amora)» = true ∧
     (context25bp1.drop 0).take 11 = ["גזלן", "דדבריהם", "כשר", "לעדות", "אשה", "גזלן", "דדברי", "תורה", "פסול", "לעדות", "אשה"] ∧
     (words.drop 59).take 6 = ["שאני", "עדות", "אשה", "דאקילו", "בה", "רבנן"]) ∧
    (admissible r false true = true ∧ admissible r true true = false ∧ admissible r false false = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AnAgentAndAWitnessToDeath
