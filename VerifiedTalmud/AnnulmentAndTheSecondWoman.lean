import VerifiedTalmud.Catalog
/-! 21b:3–4, 21b:5–6, 21b:7–9, 21b:10–12. Compare retroactive removal with cutting off the first vow prospectively. Assume no other source for the second vow and no separate release for the friend. Treat the husband’s assent as confirmation under the proposed reply. Its removal by petition reopens annulment even on the prospective account, assuming the other conditions are satisfied. Model the reply by allowing the rule for a sin offering whose owner died to apply when no atonement is needed. On that premise the animal’s fate ceases to distinguish the models. For a breach and an actual annulment the theories differ only if the breach preceded annulment. The reply pairs an unannulled opening case with a later breach despite ignorance of prior annulment. Neither comparison forces a ruling here. -/
namespace Talmud.AnnulmentAndTheSecondWoman
open Catalog

def paragraph3 : List String := ["הריני", "נזירה", "ושמע", "בעלה", "ואמר", "ואני", "אינו", "יכול", "להפר:", "איבעיא", "להו", "בעל", "מיעקר", "עקר", "או", "דלמא", "מיגז", "גייז", "למאי", "נפקא", "מינה"]
def paragraph4 : List String := ["לאשה", "שנדרה", "בנזיר", "ושמעה", "חברתה", "ואמרה", "ואני", "ושמע", "בעלה", "של", "ראשונה", "והפר", "לה", "אי", "אמרת", "מיעקר", "עקר", "ההיא", "נמי", "אישתראי", "ואי", "אמרת", "מיגז", "גייז", "איהי", "אישתראי", "חברתה", "אסירא", "מאי"]
def paragraph5 : List String := ["ת\"ש", "הריני", "נזירה", "ושמע", "בעלה", "ואמר", "ואני", "אינו", "יכול", "להפר", "ואי", "ס\"ד", "בעל", "מיגז", "גייז", "ליפר", "לאשתו", "והוא", "ליתסר", "אלא", "לאו", "ש\"מ", "בעל", "מיעקר", "עקר"]
def paragraph6 : List String := ["לא", "לעולם", "מיגז", "גייז", "ובדין", "הוא", "דליפר", "לה", "והיינו", "טעמא", "דלא", "מצי", "מיפר", "כיון", "דאמר", "לה", "ואני", "כמאן", "דאמר", "קיים", "ליכי", "דמי", "אי", "מתשיל", "אהקמתו", "מצי", "מיפר", "ואי", "לא", "לא", "מצי", "מיפר"]
def paragraph7 : List String := ["ת\"ש", "האשה", "שנדרה", "בנזיר", "והפרישה", "את", "בהמתה", "ואח\"כ", "הפר", "לה", "בעלה", "אם", "שלו", "היתה", "הבהמה", "תצא", "ותרעה", "בעדר", "ואם", "שלה", "היתה", "הבהמה", "החטאת", "תמות"]
def paragraph8 : List String := ["ואי", "ס\"ד", "בעל", "מיעקר", "עקר", "תיפוק", "לחולין", "אלא", "לאו", "ש\"מ", "בעל", "מיגז", "גייז"]
def paragraph9 : List String := ["לעולם", "אימא", "לך", "בעל", "מיעקר", "עקר", "והיינו", "טעמא", "כיון", "דלא", "צריכה", "כפרה", "הות", "כחטאת", "שמתו", "בעליה", "וגמירי", "דחטאת", "שמתו", "בעליה", "תמות"]
def paragraph10 : List String := ["ת\"ש", "האשה", "שנדרה", "בנזיר", "והיתה", "שותה", "יין", "ומטמאה", "למתים", "הרי", "זו", "סופגת", "את", "הארבעים", "היכי", "דמי", "אילימא", "דלא", "היפר", "לה", "בעל", "צריכא", "למימר"]
def paragraph11 : List String := ["אלא", "פשיטא", "דהיפר", "לה", "בעל", "ואי", "ס\"ד", "בעל", "מיעקר", "עקר", "אמאי", "סופגת", "ארבעים", "אלא", "לאו", "ש\"מ", "בעל", "מיגז", "גייז"]
def paragraph12 : List String := ["לעולם", "אימא", "לך", "בעל", "מיעקר", "עקר", "ומשום", "דקתני", "סיפא", "היפר", "לה", "בעלה", "והיא", "לא", "ידעה", "והיתה", "שותה", "יין", "ומטמאה", "למתים", "אינה", "סופגת", "את", "הארבעים"]
def context22ap1 : List String := ["תנא", "נמי", "רישא", "סופגת"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12

def stillBound (retroactive joinedBefore : Bool) := joinedBefore && !retroactive
def canAnnul (confirmed confirmationReleased : Bool) := !confirmed || confirmationReleased
def animalLost (hers retroactive ownerlessRule : Bool) :=
  hers && (!retroactive || ownerlessRule)
def liable (breach beforeRelease retroactive : Bool) :=
  breach && beforeRelease && !retroactive

theorem friend (joined : Bool) :
    ((words.drop 11).take 7 = ["בעל", "מיעקר", "עקר", "או", "דלמא", "מיגז", "גייז"] ∧
     (words.drop 45).take 4 = ["איהי", "אישתראי", "חברתה", "אסירא"]) ∧
    (stillBound false joined ≠ stillBound true joined ↔ joined = true) := by
  refine ⟨by decide, ?_⟩
  cases joined <;> decide

theorem confirmation (removed : Bool) :
    ((words.drop 65).take 4 = ["ליפר", "לאשתו", "והוא", "ליתסר"] ∧
     (words.drop 92).take 5 = ["כמאן", "דאמר", "קיים", "ליכי", "דמי"]) ∧
    (canAnnul true removed = removed ∧ (canAnnul true removed ≠ canAnnul false removed ↔ removed = false)) := by
  refine ⟨by decide, ?_⟩
  cases removed <;> decide

theorem animal (hers : Bool) :
    ((words.drop 125).take 6 = ["ואם", "שלה", "היתה", "הבהמה", "החטאת", "תמות"] ∧
     (words.drop 136).take 2 = ["תיפוק", "לחולין"] ∧
     (words.drop 156).take 4 = ["הות", "כחטאת", "שמתו", "בעליה"]) ∧
    (animalLost hers true true = animalLost hers false true ∧ (animalLost hers true false ≠ animalLost hers false false ↔ hers = true)) := by
  refine ⟨by decide, ?_⟩
  cases hers <;> decide

theorem timing (b before : Bool) :
    ((context22ap1.drop 0).take 4 = ["תנא", "נמי", "רישא", "סופגת"] ∧
     (words.drop 181).take 7 = ["אילימא", "דלא", "היפר", "לה", "בעל", "צריכא", "למימר"] ∧
     (words.drop 198).take 3 = ["אמאי", "סופגת", "ארבעים"] ∧
     (words.drop 216).take 6 = ["היפר", "לה", "בעלה", "והיא", "לא", "ידעה"]) ∧
    (liable b before true ≠ liable b before false ↔ b = true ∧ before = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases before <;> decide

end Talmud.AnnulmentAndTheSecondWoman
