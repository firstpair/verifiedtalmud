import VerifiedTalmud.Catalog
/-! 6b:6–7, 6b:13. Treat two equal roofs as width twice the half-length. With a positive extension at each end the total screened lengths exceed one roof by both extensions. Offering payment does not answer the other owner’s structural objection. The exchange continues with an offer of lodging. For the ordinary case the ensuing rule limits refusal by the height of the beams above the lower floor in handbreadths. -/
namespace Talmud.OpposingRoofsAndTwoStories
open Catalog

def paragraph6 : List String := ["אמר", "מר", "זה", "עושה", "מעקה", "לחצי", "גגו", "וזה", "עושה", "מעקה", "לחצי", "גגו", "זה", "שלא", "כנגד", "זה", "ומעדיף", "פשיטא"]
def paragraph7 : List String := ["לא", "צריכא", "דקדים", "חד", "מנייהו", "ועבד", "מהו", "דתימא", "נימא", "ליה", "אידך", "שקול", "אוזינקא", "ועבדיה", "את", "כוליה", "קמ\"ל", "דא\"ל", "את", "מ\"ט", "לא", "עבדת", "משום", "דמיתרע", "אשיתך", "אנא", "נמי", "מיתרע", "ליה", "אשיתאי"]
def paragraph13 : List String := ["הנהו", "בי", "תרי", "דהוו", "דיירי", "חד", "הוה", "דייר", "עילאי", "וחד", "הוה", "דייר", "תתאי", "איתבר", "תתאי", "א\"ל", "תתאי", "לעילאי", "תא", "ונבנייה", "אמר", "ליה", "אנא", "שפיר", "קא", "דאירנא"]
def context6bp3 : List String := ["אמר", "אביי", "שני", "בתים", "בשני", "צדי", "רשות", "הרבים", "זה", "עושה", "מעקה", "לחצי", "גגו", "וזה", "עושה", "מעקה", "לחצי", "גגו", "זה", "שלא", "כנגד", "זה", "ומעדיף"]
def context7ap1 : List String := ["אמר", "ליה", "איסתריה", "אנא", "ואבנייה", "אמר", "לית", "לי", "דוכתא", "למידר", "בה", "אמר", "ליה", "אנא", "אוגר", "לך", "דוכתא", "אמר", "ליה", "לא", "טרחנא", "לא", "קא", "מתדר", "לי", "שוף", "אכריסך", "ועול", "ושוף", "אכריסך", "ופוק"]
def context7ap2 : List String := ["אמר", "רב", "חמא", "בדינא", "קא", "מעכב", "והני", "מילי", "דלא", "מטו", "כשורי", "למטה", "מעשרה", "אבל", "מטו", "כשורי", "למטה", "מעשרה", "מצי", "א\"ל", "למטה", "מעשרה", "רשותא", "דידי", "הוא", "ולא", "משעבד", "לך"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph13

def reach (half overlap : Nat) := half + overlap
def canDelay (height : Nat) := decide (10 ≤ height)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context6bp3.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem parapets (h x : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 5 = ["זה", "עושה", "מעקה", "לחצי", "גגו"] ∧
     (words.drop 12).take 5 = ["זה", "שלא", "כנגד", "זה", "ומעדיף"] ∧
     (words.drop 43).take 5 = ["אנא", "נמי", "מיתרע", "ליה", "אשיתאי"]) ∧
    (0 < x → 2*h < reach h x + reach h x ∧ reach h x + reach h x = 2*h+2*x) := by
  refine ⟨by decide, ?_⟩
  unfold reach
  omega

theorem beams (h : Nat) :
    ((context7ap1.drop 13).take 4 = ["אנא", "אוגר", "לך", "דוכתא"] ∧
     (context7ap2.drop 13).take 5 = ["אבל", "מטו", "כשורי", "למטה", "מעשרה"] ∧
     (words.drop 61).take 2 = ["איתבר", "תתאי"] ∧
     (words.drop 66).take 2 = ["תא", "ונבנייה"] ∧
     (words.drop 70).take 4 = ["אנא", "שפיר", "קא", "דאירנא"]) ∧
    (canDelay 10 = true ∧ (canDelay h = false ↔ h < 10)) := by
  refine ⟨by decide, ?_⟩
  simp [canDelay] <;> omega

end Talmud.OpposingRoofsAndTwoStories
