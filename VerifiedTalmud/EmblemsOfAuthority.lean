import VerifiedTalmud.Catalog
/-! 41a:4, 41a:5, 41a:6–7. Record the staff, bird and globe from the Rabbis’ list as emblems. The following items enter only in the supplement. The extension by sword, crown and ring is disjoint from the initial examples. A pebble still distinguishes Rabban Shimon ben Gamliel’s broader account. The sword, crown and ring move from ordinary explanations to emblems of authority. The enlarged test changes exactly on this set. -/
namespace Talmud.EmblemsOfAuthority
open Catalog

def paragraph4 : List String := ["וחכ\"א", "אינן", "אסורין", "וכו':", "מקל", "שרודה", "את", "עצמו", "תחת", "כל", "העולם", "כולו", "כמקל:", "צפור", "שתופש", "את", "עצמו", "תחת", "כל", "העולם", "כולו", "כצפור:", "כדור", "שתופש", "את", "עצמו", "תחת", "כל", "העולם", "כולו", "ככדור"]
def paragraph5 : List String := ["תנא", "הוסיפו", "עליהן", "סייף", "עטרה", "וטבעת"]
def paragraph6 : List String := ["סייף", "מעיקרא", "סבור", "לסטים", "בעלמא", "ולבסוף", "סבור", "שהורג", "את", "עצמו", "תחת", "כל", "העולם", "כולו"]
def paragraph7 : List String := ["עטרה", "מעיקרא", "סבור", "גדיל", "כלילי", "בעלמא", "ולבסוף", "סבור", "כעטרה", "למלך", "טבעת", "מעיקרא", "סבור", "אישתיימא", "בעלמא", "ולבסוף", "סבור", "שחותם", "את", "עצמו", "תחת", "כל", "העולם", "כולו", "למיתה:"]
def context41ap8 : List String := ["רבן", "שמעון", "בן", "גמליאל", "כו':", "תנא", "אפילו", "צרור", "אפי'", "קיסם"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7

inductive Object where
  | staff | bird | globe | sword | crown | ring | pebble
  deriving DecidableEq
def first (x : Object) := x == .staff || x == .bird || x == .globe
def added (x : Object) := x == .sword || x == .crown || x == .ring
def listed (x : Object) := first x || added x

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context41ap8.drop 0).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem original :
    ((words.drop 4).take 2 = ["מקל", "שרודה"] ∧
     (words.drop 13).take 2 = ["צפור", "שתופש"] ∧
     (words.drop 22).take 2 = ["כדור", "שתופש"]) ∧
    ([Object.staff,.bird,.globe].all first = true ∧ first .sword = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem enlargement :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 32).take 5 = ["הוסיפו", "עליהן", "סייף", "עטרה", "וטבעת"]) ∧
    ((∀ x : Object, first x = true → added x = false) ∧ listed .pebble = false) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro x; cases x <;> decide
  · decide

theorem revision (x : Object) :
    ((words.drop 37).take 5 = ["סייף", "מעיקרא", "סבור", "לסטים", "בעלמא"] ∧
     (words.drop 51).take 3 = ["עטרה", "מעיקרא", "סבור"] ∧
     (words.drop 61).take 3 = ["טבעת", "מעיקרא", "סבור"]) ∧
    (listed x ≠ first x ↔ added x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.EmblemsOfAuthority
