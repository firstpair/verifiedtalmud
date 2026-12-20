import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 87a:15–16, 87a:17–18, 87a:19–20, 87a:21–22. The answer distinguishes a shared opening from bills separate from the start. Only the former can turn on the dates. For the two layouts given, classify each signature by reading direction. A first pair reading with one document occurs in the grouped layout and fails in the alternating layout. This tests the initial pair alone. For Reuven son of Ya’akov, putting son of under the first document removes the patronymic from the second. This changes the result exactly when the separate personal signature also fails. With son of on the first side, the two replies defeat the second reading independently. The word witness is missing, or the hand is known not to be Ya’akov’s. Consider only the proposed readings in this exchange. -/
namespace Talmud.TwoColumnsOfSignatures
open Catalog

def paragraph15 : List String := ["וריש", "לקיש", "מאי", "איריא", "זמן", "לכל", "אחד", "ואחד", "הא", "אמר", "זמן", "אחד", "לכולן", "נמי", "טופס", "הוי"]
def paragraph16 : List String := ["הני", "מילי", "היכא", "דלא", "ערבינהו", "מעיקרא", "אבל", "הכא", "דערבינהו", "מעיקרא", "אי", "פליג", "להו", "זמן", "אין", "אי", "לא", "לא:"]
def paragraph17 : List String := ["מתני׳", "שני", "גיטין", "שכתבן", "זה", "בצד", "זה", "ושנים", "עדים", "עברים", "באים", "מתחת", "זה", "לתחת", "זה", "ושנים", "עדים", "יונים", "באים", "מתחת", "זה", "לתחת", "זה", "את", "שהעדים", "הראשונים", "נקראין", "עמו", "כשר"]
def paragraph18 : List String := ["עד", "אחד", "עברי", "ועד", "אחד", "יוני", "ועד", "אחד", "עברי", "ועד", "אחד", "יוני", "באין", "מתחת", "זה", "לתחת", "זה", "שניהם", "פסולין:"]
def paragraph19 : List String := ["גמ׳", "וליתכשר", "האי", "בראובן", "והאי", "בבן", "יעקב", "עד", "דהא", "תנן", "בן", "איש", "פלוני", "עד", "כשר"]
def paragraph20 : List String := ["דכתב", "ראובן", "בן", "אקמא", "ויעקב", "עד", "אבתרא"]
def paragraph21 : List String := ["וליתכשר", "האי", "בראובן", "בן", "וליתכשר", "האי", "ביעקב", "עד", "דהא", "תנן", "איש", "פלוני", "עד", "כשר"]
def paragraph22 : List String := ["דלא", "כתב", "עד", "ואיבעית", "אימא", "לעולם", "דכתב", "עד", "ודידעינן", "בהא", "חתימה", "דלאו", "דיעקב", "הוא"]
def context87ap13 : List String := ["תניא", "כוותיה", "דריש", "לקיש", "חמשה", "שכתבו", "כלל", "בתוך", "הגט", "אנו", "פלוני", "ופלוני", "גירשנו", "נשותינו", "פלונית", "ופלונית", "פלוני", "גירש", "פלונית", "ופלוני", "גירש", "פלונית", "וזמן", "אחד", "לכולן", "והעדים", "מלמטה", "כולן", "כשרין", "ותנתן", "לכל", "אחת", "ואחת"]
def context87ap20 : List String := ["דכתב", "ראובן", "בן", "אקמא", "ויעקב", "עד", "אבתרא"]
def words : List String := paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22

def separate (joined splitDates : Bool) := !joined || splitDates
def firstCanRead (first second : Bool) := first == second
def secondReading (sonOnFirst witness fatherRuledOut : Bool) :=
  !sonOnFirst || (witness && !fatherRuledOut)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["וריש", "לקיש"]) else
  if p = «reuven-gittin-signature-example» then decide ((words.drop 85).take 1 = ["בראובן"]) else
  if p = «yaakov-gittin-signature-example» then decide ((words.drop 88).take 2 = ["יעקב", "עד"]) else
  false

theorem opening (j : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (context87ap13.drop 22).take 7 = ["וזמן", "אחד", "לכולן", "והעדים", "מלמטה", "כולן", "כשרין"] ∧
     (words.drop 10).take 6 = ["זמן", "אחד", "לכולן", "נמי", "טופס", "הוי"] ∧
     (words.drop 23).take 11 = ["הכא", "דערבינהו", "מעיקרא", "אי", "פליג", "להו", "זמן", "אין", "אי", "לא", "לא:"]) ∧
    (separate j true ≠ separate j false ↔ j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem firstPair (h : Bool) :
    ((words.drop 57).take 6 = ["את", "שהעדים", "הראשונים", "נקראין", "עמו", "כשר"] ∧
     (words.drop 63).take 12 = ["עד", "אחד", "עברי", "ועד", "אחד", "יוני", "ועד", "אחד", "עברי", "ועד", "אחד", "יוני"] ∧
     (words.drop 80).take 2 = ["שניהם", "פסולין:"]) ∧
    (firstCanRead h h = true ∧ firstCanRead h (!h) = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem cut (w r : Bool) :
    (inPassage «reuven-gittin-signature-example» = true ∧
     inPassage «yaakov-gittin-signature-example» = true ∧
     (words.drop 83).take 7 = ["וליתכשר", "האי", "בראובן", "והאי", "בבן", "יעקב", "עד"] ∧
     (words.drop 97).take 4 = ["דכתב", "ראובן", "בן", "אקמא"]) ∧
    (secondReading false w r ≠ secondReading true w r ↔ w = false ∨ r = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

theorem otherReading (w r : Bool) :
    (inPassage «reuven-gittin-signature-example» = true ∧
     inPassage «yaakov-gittin-signature-example» = true ∧
     (context87ap20.drop 1).take 6 = ["ראובן", "בן", "אקמא", "ויעקב", "עד", "אבתרא"] ∧
     (words.drop 108).take 4 = ["וליתכשר", "האי", "ביעקב", "עד"] ∧
     (words.drop 118).take 3 = ["דלא", "כתב", "עד"] ∧
     (words.drop 129).take 3 = ["דלאו", "דיעקב", "הוא"]) ∧
    (secondReading true w r = false ↔ w = false ∨ r = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

end Talmud.TwoColumnsOfSignatures
