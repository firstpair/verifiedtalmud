import VerifiedTalmud.Catalog
/-! 70a:13, 70a:14, 70a:15–16. Begin after a whole number of paired sanctifications. The act before removal contributes one, placing it strictly between complete pairs. Count immersion separately. Track the two switches between sacred sets starting in gold. The retrieval occurs in the intermediate white set, between sanctification on dressing and on removal. Gold is worn for the afternoon incense and the lamps. Personal clothing is outside the alternation of sacred sets. No count depends on the parenthesized immersion. -/
namespace Talmud.LastChangesOfVestments
open Catalog

def paragraph13 : List String := ["קדש", "ידיו", "ורגליו", "ופשט", "וירד", "וטבל", "ועלה", "ונסתפג"]
def paragraph14 : List String := ["הביאו", "לו", "בגדי", "לבן", "ולבש", "וקדש", "ידיו", "ורגליו", "נכנס", "להוציא", "את", "הכף", "ואת", "המחתה", "קדש", "ידיו", "ורגליו", "ופשט", "וירד", "וטבל", "עלה", "ונסתפג"]
def paragraph15 : List String := ["הביאו", "לו", "בגדי", "זהב", "ולבש", "וקדש", "ידיו", "ורגליו", "ונכנס", "להקטיר", "קטורת", "של", "בין", "הערבים", "ולהטיב", "את", "הנרות", "וקדש", "ידיו", "ורגליו", "ופשט", "(וירד", "וטבל", "עלה", "ונסתפג)"]
def paragraph16 : List String := ["הביאו", "לו", "בגדי", "עצמו", "ולבש", "ומלוין", "אותו", "עד", "ביתו", "ויום", "טוב", "היה", "עושה", "לאוהביו", "בשעה", "שיצא", "בשלום", "מן", "הקודש"]
def context70ap11 : List String := ["מתני׳", "אם", "בבגדי", "בוץ", "קורא", "קדש", "ידיו", "ורגליו", "פשט", "ירד", "וטבל", "עלה", "ונסתפג", "והביאו", "לו", "בגדי", "זהב", "ולבש", "וקדש", "ידיו", "ורגליו", "ויצא"]
def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16

inductive Garment where
  | gold | white | own
  deriving DecidableEq
def change : Garment → Garment
  | .gold => .white
  | .white => .gold
  | .own => .own
def washes (changes : Nat) := 2 * changes

theorem firstRemoval (n : Nat) :
    ((context70ap11.drop 13).take 5 = ["והביאו", "לו", "בגדי", "זהב", "ולבש"] ∧
     (words.drop 0).take 6 = ["קדש", "ידיו", "ורגליו", "ופשט", "וירד", "וטבל"]) ∧
    (washes n < washes n + 1 ∧ washes n + 1 < washes (n+1)) := by
  refine ⟨by decide, ?_⟩
  unfold washes
  omega

theorem retrievingTheImplements :
    ((words.drop 10).take 4 = ["בגדי", "לבן", "ולבש", "וקדש"] ∧
     (words.drop 17).take 5 = ["להוציא", "את", "הכף", "ואת", "המחתה"] ∧
     (words.drop 22).take 4 = ["קדש", "ידיו", "ורגליו", "ופשט"]) ∧
    (change .gold = .white ∧ change (change .gold) = .gold ∧ change (change .white) = .white) := by
  refine ⟨by decide, ?_⟩
  decide

theorem goingHome :
    ((words.drop 32).take 3 = ["בגדי", "זהב", "ולבש"] ∧
     (words.drop 39).take 5 = ["להקטיר", "קטורת", "של", "בין", "הערבים"] ∧
     (words.drop 57).take 7 = ["בגדי", "עצמו", "ולבש", "ומלוין", "אותו", "עד", "ביתו"]) ∧
    (∀ g, change g = .own ↔ g = .own) := by
  refine ⟨by decide, ?_⟩
  intro g
  cases g <;> decide

end Talmud.LastChangesOfVestments
