import VerifiedTalmud.Catalog
/-! 61b:5–9. Compare the arrival and duration formulas for an unscheduled harvest. Separately vary the broader hand-picking interpretation of Rabban Shimon ben Gamliel. Interpret the stated majority strictly. Count two times n knives. -/
namespace Talmud.HarvestVowsAndTheMajorityOfKnives
open Catalog

def paragraph5 : List String := ["מתני׳", "עד", "הקציר", "עד", "הבציר", "עד", "המסיק", "אינו", "אסור", "אלא", "עד", "שיגיע", "זה", "הכלל", "כל", "שזמנו", "קבוע", "ואמר", "עד", "שיגיע", "אסור", "עד", "שיגיע", "אמר", "עד", "שיהא", "אסור", "עד", "שיצא", "וכל", "שאין", "זמנו", "קבוע", "בין", "אמר", "עד", "שיהא", "בין", "אמר", "עד", "שיגיע", "אינו", "אסור", "אלא", "עד", "שיגיע"]
def paragraph6 : List String := ["עד", "הקיץ", "עד", "שיהא", "הקיץ", "עד", "שיתחילו", "העם", "להכניס", "בכלכלות", "עד", "שיעבור", "הקיץ", "עד", "שיקפילו", "המקצועות:"]
def paragraph7 : List String := ["גמ׳", "תנא", "כלכלה", "שאמרו", "כלכלה", "של", "תאנים", "ולא", "כלכלה", "של", "ענבים", "תניא", "הנודר", "מפירות", "הקיץ", "אין", "אסור", "אלא", "בתאנים", "רשב\"ג", "אומר", "ענבים", "בכלל", "תאנים"]
def paragraph8 : List String := ["מאי", "טעמא", "דתנא", "קמא", "קסבר", "תאנים", "מיקצצן", "בידא", "ענבים", "לא", "מיקצצן", "בידא", "רשב\"ג", "סבר", "ענבים", "נמי", "כי", "מירדדן", "מיקצצן", "בידא:"]
def paragraph9 : List String := ["עד", "שיעבור", "הקיץ", "עד", "שיכפלו", "המקצועות:", "תנא", "עד", "שיכפילו", "רוב", "המקצועות"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev throughEnd (fixed duration : Bool) := fixed && duration
abbrev included (grape broad : Bool) := !grape || broad
abbrev passed (folded total : Nat) := total < 2 * folded

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 81).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (d b : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 14).take 3 = ["כל", "שזמנו", "קבוע"] ∧
     (words.drop 29).take 4 = ["וכל", "שאין", "זמנו", "קבוע"] ∧
     (words.drop 81).take 5 = ["רשב\"ג", "אומר", "ענבים", "בכלל", "תאנים"]) ∧
    (throughEnd false d = false ∧ included false b = true ∧ included true b = b) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases b <;> decide

theorem consequence (k n : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 106).take 6 = ["עד", "שיעבור", "הקיץ", "עד", "שיכפלו", "המקצועות:"] ∧
     (words.drop 113).take 4 = ["עד", "שיכפילו", "רוב", "המקצועות"]) ∧
    (passed k (2*n) ↔ n + 1 ≤ k) := by
  refine ⟨by decide, ?_⟩
  unfold passed
  omega

end Talmud.HarvestVowsAndTheMajorityOfKnives
