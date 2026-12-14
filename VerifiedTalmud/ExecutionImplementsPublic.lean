import VerifiedTalmud.Catalog
/-! 43a:8–9. Count each of the stone, the post, the sword and the scarf once. The question adds the signalling scarf and the horse. Its answer is not assumed. -/
namespace Talmud.ExecutionImplementsPublic
open Catalog

def paragraph8 : List String := ["אחד", "עומד", "כו':", "אמר", "רב", "הונא", "פשיטא", "לי", "אחד", "אבן", "שנסקל", "בה", "ואחד", "עץ", "שנתלה", "בו", "ואחד", "סייף", "שנהרג", "בו", "ואחד", "סודר", "שנחנק", "בו", "כולן", "משל", "צבור", "מ\"ט", "דמדידיה", "לא", "אמרינן", "ליה", "זיל", "וליתיה", "וליקטול", "נפשיה"]
def paragraph9 : List String := ["בעי", "רב", "הונא", "סודר", "שמניפין", "בו", "וסוס", "שרץ", "ומעמידן", "משל", "מי", "הוא", "כיון", "דהצלה", "דידיה", "מדידיה", "הוא", "או", "דילמא", "כיון", "דבי", "דינא", "מחייבין", "למעבד", "בה", "הצלה", "מדידהו"]

def words : List String := paragraph8 ++ paragraph9


def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 5).take 1 = ["הונא"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 8).take 16 = ["אחד", "אבן", "שנסקל", "בה", "ואחד", "עץ", "שנתלה", "בו", "ואחד", "סייף", "שנהרג", "בו", "ואחד", "סודר", "שנחנק", "בו"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (x y : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 39).take 6 = ["סודר", "שמניפין", "בו", "וסוס", "שרץ", "ומעמידן"]) ∧
    (x = 1 → y = 1 → x + y = 2 ∧ 4 + (x + y) = 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ExecutionImplementsPublic
