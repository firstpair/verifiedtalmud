import VerifiedTalmud.Catalog
/-! 20a:8–9, 20a:10, 20a:12, 20a:13. After Rav Aḥa son of Rav Ika’s distinction, Reish Lakish answers the further proof by dating dedication. Compare treating the house as detached throughout with looking at the materials at dedication. A cave is attached independently of any construction sequence. Only the stone house changes classification when the order is reversed. Assume one qualifying use without a mixture of compliance and deviation. The two coordinates give principal and agent liability. A substitution is a deviation. For the cumulative instruction count separately the requested amount, the agent’s excess and the guests’ excess. Equal increments of a positive portion reproduce the pattern one, two, three. -/
namespace Talmud.AHouseAndAnInstruction
open Catalog

def paragraph8 : List String := ["לימא", "מסייע", "ליה", "הדר", "בבית", "של", "הקדש", "כיון", "שנהנה", "ממנה", "מעל", "אמר", "ריש", "לקיש", "התם", "בשהקדישו", "ולבסוף", "בנאו"]
def paragraph9 : List String := ["אבל", "בנאו", "ולבסוף", "הקדישו", "מאי", "לא", "מעל", "מאי", "איריא", "רהיט", "ותני", "הדר", "בבית", "של", "מערה", "לא", "מעל", "לימא", "הדר", "בבית", "של", "אבנים", "שבנאו", "ולבסוף", "הקדישו", "לא", "מעל"]
def paragraph10 : List String := ["אמרי", "הא", "פסיקא", "ליה", "הא", "לא", "פסיקא", "ליה"]
def paragraph12 : List String := ["מתני׳", "השליח", "שעשה", "שליחותו", "בעל", "הבית", "מעל", "לא", "עשה", "שליחותו", "השליח", "מעל"]
def paragraph13 : List String := ["כיצד", "אמר", "לו", "תן", "בשר", "לאורחים", "ונתן", "להם", "כבד", "כבד", "ונתן", "להם", "בשר", "השליח", "מעל", "אמר", "לו", "תן", "להם", "חתיכה", "חתיכה", "והוא", "אומר", "טלו", "שתים", "והם", "נטלו", "שלש", "כולם", "מעלו:"]
def context20ap6 : List String := ["וכיון", "דבני", "לה", "מיהת", "מעל", "לימא", "מסייע", "ליה", "לרב", "דאמר", "רב", "המשתחוה", "לבית", "אסרו"]
def context20ap7 : List String := ["אמר", "רב", "אחא", "בריה", "דרב", "איקא", "הנאה", "הנראת", "לעינים", "אסרה", "תורה"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph12 ++ paragraph13

def detachedAtGift (cave builtFirst : Bool) := !cave && !builtFirst
def assigned (follows : Bool) := (follows,!follows)
def portions (asked ordered taken : Nat) := (asked, ordered - asked, taken - ordered)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context20ap6.drop 9).take 3 = ["דאמר", "רב", "המשתחוה"]) else
  if p = «rav-aha-b-rav-iqa» then decide ((context20ap7.drop 1).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 11).take 3 = ["אמר", "ריש", "לקיש"]) else
  false

theorem construction (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (context20ap7.drop 6).take 5 = ["הנאה", "הנראת", "לעינים", "אסרה", "תורה"] ∧
     (words.drop 11).take 7 = ["אמר", "ריש", "לקיש", "התם", "בשהקדישו", "ולבסוף", "בנאו"] ∧
     (words.drop 18).take 7 = ["אבל", "בנאו", "ולבסוף", "הקדישו", "מאי", "לא", "מעל"]) ∧
    (detachedAtGift false b ≠ true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem categorical (c b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 45).take 8 = ["אמרי", "הא", "פסיקא", "ליה", "הא", "לא", "פסיקא", "ליה"]) ∧
    (detachedAtGift c b ≠ detachedAtGift c (!b) ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

theorem eitherPrincipalOrAgent (f : Bool) :
    ((words.drop 54).take 6 = ["השליח", "שעשה", "שליחותו", "בעל", "הבית", "מעל"] ∧
     (words.drop 60).take 5 = ["לא", "עשה", "שליחותו", "השליח", "מעל"]) ∧
    ((assigned f).1 ≠ (assigned f).2 ∧ ((assigned f).2 = true ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem threeContributors (x : Nat) :
    ((words.drop 68).take 6 = ["תן", "בשר", "לאורחים", "ונתן", "להם", "כבד"] ∧
     (words.drop 88).take 7 = ["טלו", "שתים", "והם", "נטלו", "שלש", "כולם", "מעלו:"]) ∧
    (portions x (2*x) (3*x) = (x,x,x) ∧ (0 < x → x < 2*x ∧ 2*x < 3*x)) := by
  refine ⟨by decide, ?_⟩
  simp [portions] <;> omega

end Talmud.AHouseAndAnInstruction
