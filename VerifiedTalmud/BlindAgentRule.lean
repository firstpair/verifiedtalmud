import VerifiedTalmud.Catalog
/-! 23a:18–21. The flags record sight at the start and at the end. This is the inference Abaye raises as an objection, which the Gemara goes on to answer. Rav Ashi stresses that the rule speaks of competence of mind at the start and at the end. -/
namespace Talmud.BlindAgentRule
open Catalog

def paragraph18 : List String := ["אלא", "א\"ר", "יוסף", "הכא", "בחוצה", "לארץ", "עסקינן", "דבעי", "למימר", "בפני", "נכתב", "ובפני", "נחתם", "ולא", "מצי", "למימר"]
def paragraph19 : List String := ["א\"ל", "אביי", "אלא", "מעתה", "פתוח", "ונסתמא", "דמצי", "אמר", "הכי", "נמי", "דכשר", "והא", "קתני", "פתוח", "ונסתמא", "וחזר", "ונתפתח", "כשר", "חזר", "ונתפתח", "אין", "לא", "חזר", "ונתפתח", "לא"]
def paragraph20 : List String := ["ה\"ה", "דאף", "על", "גב", "דלא", "חזר", "ונתפתח", "ואיידי", "דקתני", "שפוי", "ונשתטה", "וחזר", "ונשתפה", "טעמא", "דחזר", "ונשתפה", "הא", "לא", "חזר", "ונשתפה", "לא", "תנא", "נמי", "פתוח", "ונסתמא", "וחזר", "ונתפתח"]
def paragraph21 : List String := ["אמר", "רב", "אשי", "דיקא", "נמי", "דקתני", "זה", "הכלל", "כל", "שתחילתו", "וסופו", "בדעת", "כשר", "ולא", "קתני", "כל", "שתחילתו", "וסופו", "בכשרות", "כשר", "ש\"מ"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
abbrev fit (startSeeing endSeeing : Bool) := startSeeing && endSeeing
abbrev ruleByMind (startMind endMind : Bool) := startMind && endMind

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 1 = ["יוסף"]) else
  if p = «abaye» then decide ((words.drop 17).take 1 = ["אביי"]) else
  if p = «rav-ashi» then decide ((words.drop 70).take 1 = ["אשי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 34).take 7 = ["חזר", "ונתפתח", "אין", "לא", "חזר", "ונתפתח", "לא"]) ∧
    (fit true e = false ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (s e : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 81).take 7 = ["ולא", "קתני", "כל", "שתחילתו", "וסופו", "בכשרות", "כשר"]) ∧
    (ruleByMind s e = true ↔ s = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

end Talmud.BlindAgentRule
