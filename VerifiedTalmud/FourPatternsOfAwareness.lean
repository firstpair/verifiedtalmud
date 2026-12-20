import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoExpandedToFour
/-! 2a:1–4, 2a:5–6, 2a:7. Reuse the two-by-two count from Shabbat for the four parallel formulations. Count entries within each heading, without identifying actions across headings. Fix the initial awareness and intervening lapse. The inner goat suspends the consequence until discovery places the person in the individual sliding-scale class. Initial and final awareness are independent. Reserve the fourth case for the subsequent calendar dispute between Rabbi Yehuda and Rabbi Shimon. The two goat assignments occupy exactly the two cases with one awareness. -/
namespace Talmud.FourPatternsOfAwareness
open Catalog

def paragraph1 : List String := ["מתני׳", "שבועות", "שתים", "שהן", "ארבע"]
def paragraph2 : List String := ["ידיעות", "הטומאה", "שתים", "שהן", "ארבע"]
def paragraph3 : List String := ["יציאות", "השבת", "שתים", "שהן", "ארבע"]
def paragraph4 : List String := ["מראות", "נגעים", "שנים", "שהן", "ארבעה"]
def paragraph5 : List String := ["את", "שיש", "בה", "ידיעה", "בתחלה", "וידיעה", "בסוף", "והעלם", "בינתים", "הרי", "זה", "בעולה", "ויורד"]
def paragraph6 : List String := ["יש", "בה", "ידיעה", "בתחלה", "ואין", "בה", "ידיעה", "בסוף", "שעיר", "הנעשה", "בפנים", "ויום", "הכפורים", "תולה", "עד", "שיודע", "לו", "ויביא", "בעולה", "ויורד"]
def paragraph7 : List String := ["אין", "בה", "ידיעה", "בתחלה", "אבל", "יש", "בה", "ידיעה", "בסוף", "שעיר", "הנעשה", "בחוץ", "ויום", "הכפורים", "מכפר", "שנאמר", "(במדבר", "כט,", "יא)", "מלבד", "חטאת", "הכפורים", "על", "מה", "שזה", "מכפר", "זה", "מכפר", "מה", "הפנימי", "אין", "מכפר", "אלא", "על", "דבר", "שיש", "בה", "ידיעה", "אף", "החיצון", "אין", "מכפר", "אלא", "על", "דבר", "שיש", "בה", "ידיעה"]
def context2ap8 : List String := ["ועל", "שאין", "בה", "ידיעה", "לא", "בתחלה", "ולא", "בסוף", "שעירי", "הרגלים", "ושעירי", "ראשי", "חדשים", "מכפרין", "דברי", "ר'", "יהודה", "ר\"ש", "אומר", "שעירי", "הרגלים", "מכפרין", "אבל", "לא", "שעירי", "ראשי", "חדשים", "ועל", "מה", "שעירי", "ראשי", "חדשים", "מכפרין"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7

inductive Response where
  | individual | suspend | outside | calendar
  deriving DecidableEq
open TwoExpandedToFour
def response (initial later : Bool) :=
  if initial then (if later then Response.individual else .suspend)
  else if later then .outside else .calendar
def needsKnowledge (r : Response) := decide (r ≠ .calendar)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context2ap8.drop 14).take 3 = ["דברי", "ר'", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((context2ap8.drop 17).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem parallelCounts (n : Nat) :
    ((words.drop 1).take 4 = ["שבועות", "שתים", "שהן", "ארבע"] ∧
     (words.drop 5).take 5 = ["ידיעות", "הטומאה", "שתים", "שהן", "ארבע"] ∧
     (words.drop 10).take 5 = ["יציאות", "השבת", "שתים", "שהן", "ארבע"] ∧
     (words.drop 15).take 5 = ["מראות", "נגעים", "שנים", "שהן", "ארבעה"]) ∧
    (n * pairCount 2 2 = 2*n + 2*n ∧ 4 * pairCount 2 2 = 16) := by
  refine ⟨by decide, ?_⟩
  simp [pairCount] <;> omega

theorem laterDiscovery (l : Bool) :
    ((words.drop 25).take 4 = ["וידיעה", "בסוף", "והעלם", "בינתים"] ∧
     (words.drop 46).take 7 = ["תולה", "עד", "שיודע", "לו", "ויביא", "בעולה", "ויורד"]) ∧
    ((response true l = .suspend ↔ l = false) ∧ (response true l = .individual ↔ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem sharedCondition (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context2ap8.drop 0).take 8 = ["ועל", "שאין", "בה", "ידיעה", "לא", "בתחלה", "ולא", "בסוף"] ∧
     (words.drop 53).take 9 = ["אין", "בה", "ידיעה", "בתחלה", "אבל", "יש", "בה", "ידיעה", "בסוף"] ∧
     (words.drop 91).take 10 = ["אף", "החיצון", "אין", "מכפר", "אלא", "על", "דבר", "שיש", "בה", "ידיעה"]) ∧
    ((needsKnowledge (response a b) = true ↔ a = true ∨ b = true) ∧ (response a b = .suspend ∨ response a b = .outside ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FourPatternsOfAwareness
