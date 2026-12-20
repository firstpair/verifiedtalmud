import VerifiedTalmud.Catalog
/-! 33b:4, 33b:11–12, 33b:13. Use Abaye’s allocated mentions of morning and give atonement priority only on a tie. Three outrank two even without the secondary criterion. Keep the textual order of the last two lamps and incense. Read the doubled morning for incense as placing it before the limbs, using strict stages. Apply the priority of the morning burnt offering to place its limbs before its meal offering. Combine that with the immediately preceding priority of incense. -/
namespace Talmud.MorningPriorityAndTheFiveLamps
open Catalog

def paragraph4 : List String := ["חד", "שדייה", "להטבת", "חמש", "נרות", "דליקדמי", "לדם", "התמיד", "דהכא", "תלתא", "והכא", "תרי"]
def paragraph11 : List String := ["והטבת", "שתי", "נרות", "קודמת", "לקטורת", "דאמר", "קרא", "בהיטיבו", "את", "הנרות", "והדר", "יקטירנה"]
def paragraph12 : List String := ["וקטורת", "לאברים", "דתניא", "יוקדם", "דבר", "שנאמר", "בו", "בבקר", "בבקר", "לדבר", "שלא", "נאמר", "בו", "אלא", "בקר", "אחד", "בלבד"]
def paragraph13 : List String := ["ואברים", "למנחה", "דתניא", "מניין", "שלא", "יהא", "דבר", "קודם", "לתמיד", "של", "שחר"]
def context33bp3 : List String := ["והטבת", "חמש", "נרות", "קודם", "לדם", "התמיד", "ודם", "התמיד", "קודם", "להטבת", "שתי", "נרות", "מאי", "טעמא", "אמר", "אביי", "ההוא", "בבקר", "בבקר", "דשני", "גזירי", "עצים", "דלא", "צריכי", "שדינהו", "להכא", "חד", "שדייה", "להטבת", "חמש", "נרות", "דליקדמי", "לדם", "התמיד", "וחד", "שדייה", "לדם", "התמיד", "דנקדמיה", "להטבת", "שתי", "נרות"]
def context33bp5 : List String := ["וחד", "שדייה", "לדם", "התמיד", "דנקדמיה", "להטבת", "שתי", "נרות", "אע\"ג", "דהכא", "תרי", "והכא", "תרי", "מכפר", "עדיף"]
def context34ap1 : List String := ["ת\"ל", "(ויקרא", "ו,", "ה)", "וערך", "עליה", "העולה", "ואמר", "רבא", "העולה", "היא", "עולה", "ראשונה"]
def words : List String := paragraph4 ++ paragraph11 ++ paragraph12 ++ paragraph13

def priority (mentions other : Nat) (atonement : Bool) :=
  decide (other < mentions) || (decide (other = mentions) && atonement)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context33bp3.drop 14).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((context34ap1.drop 7).take 2 = ["ואמר", "רבא"]) else
  false

theorem threeAgainstTwo (a : Bool) :
    (inPassage «abaye» = true ∧
     (context33bp5.drop 13).take 2 = ["מכפר", "עדיף"] ∧
     (words.drop 8).take 4 = ["דהכא", "תלתא", "והכא", "תרי"]) ∧
    (priority 3 2 false = true ∧ priority 2 3 a = false ∧ priority 2 2 a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem twoLampsThenIncense (lamps incense limbs : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 17).take 7 = ["דאמר", "קרא", "בהיטיבו", "את", "הנרות", "והדר", "יקטירנה"] ∧
     (words.drop 31).take 10 = ["בבקר", "בבקר", "לדבר", "שלא", "נאמר", "בו", "אלא", "בקר", "אחד", "בלבד"]) ∧
    (lamps < incense → incense < limbs → lamps + 2 ≤ limbs) := by
  refine ⟨by decide, ?_⟩
  omega

theorem firstBurntOffering (incense limbs meal : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (context34ap1.drop 9).take 4 = ["העולה", "היא", "עולה", "ראשונה"] ∧
     (words.drop 44).take 8 = ["מניין", "שלא", "יהא", "דבר", "קודם", "לתמיד", "של", "שחר"]) ∧
    (incense < limbs → limbs < meal → incense < meal ∧ meal ≠ limbs) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MorningPriorityAndTheFiveLamps
