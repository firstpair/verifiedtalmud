import VerifiedTalmud.Catalog
import VerifiedTalmud.Shema
/-! 2a:4, 2a:5, 2a:12–13, 2a:14. In the existing night model assume a return at or after the safeguard. The duty remains precisely if they have not read and the return precedes dawn. Equality at dawn is outside the window. The examples explain the protective cutoff. Apply the existing safeguard theorem to a delay measured from midnight. Exactly the delays shorter than the remaining interval preserve an unread obligation after the safeguard. For the priest whose remaining conditions are those discussed, the appearance of stars permits eating teruma regardless of the outstanding offering. The wording therefore identifies the same opening under both offering states. The page break separates the question from its alternative about the person. Compare the completed day and individual purification as distinct predicates before Rabba bar Rav Sheila’s grammatical answer. -/
namespace Talmud.ReturningFromTheWeddingFeast
open Catalog

def paragraph4 : List String := ["מעשה", "ובאו", "בניו", "מבית", "המשתה", "אמרו", "לו", "לא", "קרינו", "את", "שמע", "אמר", "להם", "אם", "לא", "עלה", "עמוד", "השחר", "חייבין", "אתם", "לקרות", "ולא", "זו", "בלבד", "אמרו", "אלא", "כל", "מה", "שאמרו", "חכמים", "עד", "חצות", "מצותן", "עד", "שיעלה", "עמוד", "השחר"]
def paragraph5 : List String := ["הקטר", "חלבים", "ואברים", "מצותן", "עד", "שיעלה", "עמוד", "השחר", "וכל", "הנאכלים", "ליום", "אחד", "מצותן", "עד", "שיעלה", "עמוד", "השחר", "אם", "כן", "למה", "אמרו", "חכמים", "עד", "חצות", "כדי", "להרחיק", "אדם", "מן", "העבירה:"]
def paragraph12 : List String := ["אמר", "מר", "משעה", "שהכהנים", "נכנסים", "לאכול", "בתרומתן.", "מכדי", "כהנים", "אימת", "קא", "אכלי", "תרומה", "משעת", "צאת", "הכוכבים", "לתני", "משעת", "צאת", "הכוכבים."]
def paragraph13 : List String := ["מלתא", "אגב", "אורחיה", "קמשמע", "לן", "כהנים", "אימת", "קא", "אכלי", "בתרומה", "משעת", "צאת", "הכוכבים", "והא", "קמשמע", "לן", "דכפרה", "לא", "מעכבא", "כדתניא", "ובא", "השמש", "וטהר", "ביאת", "שמשו", "מעכבתו", "מלאכול", "בתרומה", "ואין", "כפרתו", "מעכבתו", "מלאכול", "בתרומה."]
def paragraph14 : List String := ["וממאי", "דהאי", "ובא", "השמש", "ביאת", "השמש", "והאי", "וטהר", "טהר", "יומא"]
def context2ap3 : List String := ["רבן", "גמליאל", "אומר", "עד", "שיעלה", "עמוד", "השחר."]
def context2ap2 : List String := ["וחכמים", "אומרים", "עד", "חצות."]
def context2ap1 : List String := ["מתני׳", "מאימתי", "קורין", "את", "שמע", "בערבין.", "משעה", "שהכהנים", "נכנסים", "לאכול", "בתרומתן", "עד", "סוף", "האשמורה", "הראשונה", "דברי", "רבי", "אליעזר."]
def context2bp1 : List String := ["דילמא", "ביאת", "אורו", "הוא", "ומאי", "וטהר", "טהר", "גברא"]
def context2bp2 : List String := ["אמר", "רבה", "בר", "רב", "שילא", "אם", "כן", "לימא", "קרא", "ויטהר", "מאי", "וטהר", "טהר", "יומא", "כדאמרי", "אינשי", "איערב", "שמשא", "ואדכי", "יומא."]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph12 ++ paragraph13 ++ paragraph14

open Shema
def canEat (stars _atoned : Bool) := stars
def completed (endOfDay personalPurity readsDay : Bool) := if readsDay then endOfDay else personalPurity

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((context2ap3.drop 0).take 2 = ["רבן", "גמליאל"]) else
  false

theorem owed (n : Night) (t : Nat) (readIt : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (context2ap2.drop 0).take 4 = ["וחכמים", "אומרים", "עד", "חצות."] ∧
     (words.drop 7).take 4 = ["לא", "קרינו", "את", "שמע"] ∧
     (words.drop 13).take 8 = ["אם", "לא", "עלה", "עמוד", "השחר", "חייבין", "אתם", "לקרות"]) ∧
    (n.midnight ≤ t → (stillOwed n t readIt ↔ readIt = false ∧ t < n.dawn)) := by
  refine ⟨by decide, ?_⟩
  intro h
  have := n.starts
  have := n.early
  unfold stillOwed onTime
  simp [deadline] <;> omega

theorem distance (n : Night) (d : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     (context2ap2.drop 0).take 4 = ["וחכמים", "אומרים", "עד", "חצות."] ∧
     (words.drop 37).take 8 = ["הקטר", "חלבים", "ואברים", "מצותן", "עד", "שיעלה", "עמוד", "השחר"] ∧
     (words.drop 61).take 5 = ["כדי", "להרחיק", "אדם", "מן", "העבירה:"]) ∧
    ((stillOwed n (n.midnight + d) false ∧ ¬onTime n .midnight (n.midnight + d)) ↔ d < n.dawn - n.midnight) := by
  refine ⟨by decide, ?_⟩
  rw [missed_safeguard_iff]
  omega

theorem opening (stars : Bool) :
    ((context2ap1.drop 6).take 5 = ["משעה", "שהכהנים", "נכנסים", "לאכול", "בתרומתן"] ∧
     (words.drop 82).take 4 = ["לתני", "משעת", "צאת", "הכוכבים."] ∧
     (words.drop 109).take 10 = ["ביאת", "שמשו", "מעכבתו", "מלאכול", "בתרומה", "ואין", "כפרתו", "מעכבתו", "מלאכול", "בתרומה."]) ∧
    (canEat stars true = canEat stars false ∧ (canEat stars false = true ↔ stars = true)) := by
  refine ⟨by decide, ?_⟩
  cases stars <;> decide

theorem referent (day person : Bool) :
    ((context2bp1.drop 0).take 8 = ["דילמא", "ביאת", "אורו", "הוא", "ומאי", "וטהר", "טהר", "גברא"] ∧
     (context2bp2.drop 0).take 5 = ["אמר", "רבה", "בר", "רב", "שילא"] ∧
     (words.drop 119).take 10 = ["וממאי", "דהאי", "ובא", "השמש", "ביאת", "השמש", "והאי", "וטהר", "טהר", "יומא"]) ∧
    (completed day person true ≠ completed day person false ↔ day ≠ person) := by
  refine ⟨by decide, ?_⟩
  cases day <;> cases person <;> decide

end Talmud.ReturningFromTheWeddingFeast
