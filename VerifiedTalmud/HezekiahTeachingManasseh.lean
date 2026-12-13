import VerifiedTalmud.Catalog
/-! 101b:1. The question assumes that Hezekiah did teach Manasseh. Failure to reform therefore challenges the sufficiency of teaching, without establishing an absence of teaching. Once failure to heed is fixed, the example counters the claim that teaching ensures reform precisely because instruction took place. -/
namespace Talmud.HezekiahTeachingManasseh
open Catalog

def words : List String := ["(משלי", "כה,", "א)", "גם", "אלה", "משלי", "שלמה", "אשר", "העתיקו", "אנשי", "חזקיה", "מלך", "יהודה", "וכי", "חזקיה", "מלך", "יהודה", "לכל", "העולם", "כולו", "לימד", "תורה", "ולמנשה", "בנו", "לא", "לימד", "תורה", "אלא", "מכל", "טורח", "שטרח", "בו", "ומכל", "עמל", "שעמל", "בו", "לא", "העלהו", "למוטב", "אלא", "יסורין", "שנאמר", "(דברי", "הימים", "ב", "לג,", "י)", "וידבר", "ה'", "אל", "מנשה", "ואל", "עמו", "ולא", "הקשיבו", "ויבא", "ה'", "עליהם", "את", "שרי", "הצבא", "אשר", "למלך", "אשור", "וילכדו", "את", "מנשה", "בחוחים", "ויאסרוהו", "בנחשתים", "ויוליכהו", "בבלה"]

def refutes (taught reformed : Bool) := taught && !reformed

def inPassage (p : Person) : Bool :=
  if p = «hezekiah» then decide ((words.drop 10).take 1 = ["חזקיה"]) else
  if p = «menasseh-(king-of-judah)» then decide ((words.drop 50).take 1 = ["מנשה"]) else
  if p = «king-solomon» then decide ((words.drop 6).take 1 = ["שלמה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «hezekiah» = true ∧
     inPassage «menasseh-(king-of-judah)» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 5).take 6 = ["משלי", "שלמה", "אשר", "העתיקו", "אנשי", "חזקיה"] ∧
     (words.drop 22).take 5 = ["ולמנשה", "בנו", "לא", "לימד", "תורה"]) ∧
    (refutes true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (t : Bool) :
    (inPassage «hezekiah» = true ∧
     inPassage «menasseh-(king-of-judah)» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 36).take 5 = ["לא", "העלהו", "למוטב", "אלא", "יסורין"] ∧
     (words.drop 53).take 2 = ["ולא", "הקשיבו"]) ∧
    (refutes t false = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.HezekiahTeachingManasseh
