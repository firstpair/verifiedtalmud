import VerifiedTalmud.Catalog
/-! 103a:1–2, 103a:3, 103a:8, 103a:9, 103a:10. Abaye interprets the transaction as purchase in someone else’s name. With no express arrangement or declaration before the seller, mere knowledge leaves the buyer to seek a deed from the nominee. In this case a demand made before the seller is understood as directed to him. Contrast reliance on private knowledge with this witnessed stipulation. For a sworn denial at the threshold, compare a court agent during the victim’s life with the heirs after death. Limit the choices to those substitutions for personal delivery. Use positive subunits per peruta and remaining principal after deductions. The unpaid fifth alone does not change the threshold. Follow Rav Pappa’s later qualification for a missing object. Follow the sentence onto the next side. After payment of the old principal the next denied amount is tested afresh against one peruta. No rounding convention for computing fifths is required. -/
namespace Talmud.ASecondDeedAndTheRemainingPrincipal
open Catalog

def paragraph1 : List String := ["אין", "כופין", "את", "המוכר", "למכור", "זימנא", "אחריתי", "ואם", "אמר", "לו", "על", "מנת", "כופין", "את", "המוכר", "למכור"]
def paragraph2 : List String := ["אמר", "מר", "הלוקח", "שדה", "בשם", "חבירו", "אין", "כופין", "את", "המוכר", "למכור", "זימנא", "אחריתי", "פשיטא", "מהו", "דתימא", "מצי", "א\"ל", "מידע", "ידעת", "דאנא", "לנפשאי", "שקילנא", "ופנחיא", "בעלמא", "הוא", "דקבעינא", "וזוזי", "בכדי", "לא", "שדינא", "אלא", "אדעתא", "דכתב", "ליה", "שטרא", "אחרינא", "קא", "משמע", "לן", "דאמר", "ליה", "עניינא", "עבדי", "לך", "בהדי", "ההוא", "דזבנת", "ליה", "בשמיה", "ויכתוב", "לך", "שטרא", "אחרינא"]
def paragraph3 : List String := ["ואם", "אמר", "לו", "על", "מנת", "כופין", "את", "המוכר", "למכור", "פשיטא", "לא", "צריכא", "דאמר", "להו", "לסהדי", "קמיה", "דידיה", "חזו", "דשטרא", "אחרינא", "קא", "בעינא", "מהו", "דתימא", "מצי", "א\"ל", "אמינא", "שטרא", "מהיאך", "דקא", "שקלת", "בשמיה", "קאמרת", "קא", "משמע", "לן", "דאמר", "ליה", "להכי", "טרחי", "ואמרי", "להו", "לעדים", "קמך", "דמינך", "הוא", "דקא", "בעינא"]
def paragraph8 : List String := ["מתני׳", "הגוזל", "את", "חבירו", "שוה", "פרוטה", "ונשבע", "לו", "יוליכנו", "אחריו", "למדי", "לא", "יתן", "לא", "לבנו", "ולא", "לשלוחו", "אבל", "נותן", "לשליח", "בית", "דין", "ואם", "מת", "יחזיר", "ליורשיו"]
def paragraph9 : List String := ["נתן", "לו", "את", "הקרן", "ולא", "נתן", "לו", "את", "החומש", "מחל", "לו", "על", "הקרן", "ולא", "מחל", "לו", "על", "החומש", "מחל", "לו", "על", "זה", "ועל", "זה", "חוץ", "מפחות", "שוה", "פרוטה", "בקרן", "אינו", "צריך", "לילך", "אחריו", "נתן", "לו", "את", "החומש", "ולא", "נתן", "לו", "את", "הקרן", "מחל", "לו", "על", "החומש", "ולא", "מחל", "לו", "על", "הקרן", "מחל", "לו", "על", "זה", "ועל", "זה", "חוץ", "משוה", "פרוטה", "בקרן", "צריך", "לילך", "אחריו"]
def paragraph10 : List String := ["נתן", "לו", "את", "הקרן", "ונשבע", "לו", "על", "החומש"]
def context102bp20 : List String := ["אלא", "אמר", "אביי", "ה\"ק", "הלוקח", "שדה", "בשם", "חבירו", "(ריש", "גלותא)"]
def context103bp1 : List String := ["הרי", "זה", "משלם", "חומש", "על", "חומש", "עד", "שיתמעט", "הקרן", "משוה", "פרוטה"]
def context105ap3 : List String := ["חוץ", "מפחות", "שוה", "פרוטה", "בקרן", "כו':", "אמר", "רב", "פפא", "לא", "שנו", "אלא", "שאין", "גזילה", "קיימת", "אבל", "גזילה", "קיימת", "צריך", "לילך", "אחריו", "חיישינן", "שמא", "תייקר"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph8 ++ paragraph9 ++ paragraph10

def deed (express statedBeforeSeller _knownPurpose : Bool) := express || statedBeforeSeller
def deliver (alive court heir : Bool) := if alive then court else heir
def travel (principal _fifth unit : Nat) := unit ≤ principal
def nextClaim (unpaidFifth unit : Nat) := travel unpaidFifth 0 unit

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context102bp20.drop 0).take 3 = ["אלא", "אמר", "אביי"]) else
  false

theorem nominee (knew : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 7 = ["אין", "כופין", "את", "המוכר", "למכור", "זימנא", "אחריתי"] ∧
     (words.drop 34).take 5 = ["מידע", "ידעת", "דאנא", "לנפשאי", "שקילנא"]) ∧
    (deed false false knew = false ∧ deed true false knew = true) := by
  refine ⟨by decide, ?_⟩
  cases knew <;> decide

theorem witnesses (beforeSeller knew : Bool) :
    ((words.drop 82).take 5 = ["דאמר", "להו", "לסהדי", "קמיה", "דידיה"] ∧
     (words.drop 108).take 6 = ["להכי", "טרחי", "ואמרי", "להו", "לעדים", "קמך"]) ∧
    (deed false beforeSeller knew = true ↔ beforeSeller = true) := by
  refine ⟨by decide, ?_⟩
  cases beforeSeller <;> cases knew <;> decide

theorem recipient (living : Bool) :
    ((words.drop 126).take 3 = ["יוליכנו", "אחריו", "למדי"] ∧
     (words.drop 135).take 9 = ["אבל", "נותן", "לשליח", "בית", "דין", "ואם", "מת", "יחזיר", "ליורשיו"]) ∧
    (deliver living true false = living ∧ deliver living false true = !living) := by
  refine ⟨by decide, ?_⟩
  cases living <;> decide

theorem minimum (p f g u : Nat) :
    ((context105ap3.drop 9).take 6 = ["לא", "שנו", "אלא", "שאין", "גזילה", "קיימת"] ∧
     (words.drop 168).take 9 = ["חוץ", "מפחות", "שוה", "פרוטה", "בקרן", "אינו", "צריך", "לילך", "אחריו"] ∧
     (words.drop 201).take 7 = ["חוץ", "משוה", "פרוטה", "בקרן", "צריך", "לילך", "אחריו"]) ∧
    (0 < u → (travel p f u ↔ travel p g u) ∧ ¬ travel (u-1) f u ∧ travel u 0 u) := by
  refine ⟨by decide, ?_⟩
  unfold travel
  omega

theorem recursion (f u : Nat) :
    ((context103bp1.drop 3).take 8 = ["חומש", "על", "חומש", "עד", "שיתמעט", "הקרן", "משוה", "פרוטה"] ∧
     (words.drop 208).take 8 = ["נתן", "לו", "את", "הקרן", "ונשבע", "לו", "על", "החומש"]) ∧
    (0 < u → ¬ travel 0 f u ∧ (nextClaim f u ↔ u ≤ f)) := by
  refine ⟨by decide, ?_⟩
  unfold nextClaim travel
  omega

end Talmud.ASecondDeedAndTheRemainingPrincipal
