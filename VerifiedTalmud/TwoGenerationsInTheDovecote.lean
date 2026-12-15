import VerifiedTalmud.Catalog
/-! 80a:1–3. In Kahana’s distinction the first pair keeps the mother and the next keeps the daughter. Assume mates present. Leave Kahana unnumbered. Use the stated asymmetric attachment as the model of staying in the dovecote. -/
namespace Talmud.TwoGenerationsInTheDovecote
open Catalog

def paragraph1 : List String := ["מתני׳", "הלוקח", "פירות", "שובך", "מחבירו", "מפריח", "בריכה", "ראשונה", "פירות", "כוורת", "נוטל", "ג'", "נחילים", "ומסרס", "חלות", "דבש", "מניח", "שתי", "חלות", "זיתים", "לקוץ", "מניח", "שתי", "גרופיות:"]
def paragraph2 : List String := ["גמ׳", "והתניא", "בריכה", "ראשונה", "ושניה", "אמר", "רב", "כהנא", "לא", "קשיא", "הא", "לה", "הא", "לאמה"]
def paragraph3 : List String := ["מאי", "שנא", "אמה", "דמיצטוותא", "אברתא", "ואזוגא", "דשבקינן", "לה", "איהי", "נמי", "תיצטוותא", "אאמה", "ואזוגא", "דשבקינן", "לה", "אמה", "אברתא", "מיצטוותא", "ברתא", "אאמה", "לא", "מיצטוותא:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev stays (youngerPair _olderPair : Bool) := youngerPair
abbrev bothStay (first second : Bool) := stays first false && stays second true

theorem textualCase (s : Bool) :
    ((words.drop 5).take 3 = ["מפריח", "בריכה", "ראשונה"] ∧
     (words.drop 25).take 13 = ["והתניא", "בריכה", "ראשונה", "ושניה", "אמר", "רב", "כהנא", "לא", "קשיא", "הא", "לה", "הא", "לאמה"]) ∧
    (bothStay true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (o : Bool) :
    ((words.drop 53).take 7 = ["אמה", "אברתא", "מיצטוותא", "ברתא", "אאמה", "לא", "מיצטוותא:"]) ∧
    (stays false o = false ∧ stays true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TwoGenerationsInTheDovecote
