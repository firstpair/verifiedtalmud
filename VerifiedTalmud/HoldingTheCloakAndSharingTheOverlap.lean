import VerifiedTalmud.Catalog
/-! 2a:1, 2a:2, 2a:3–4, 2a:5–6, 2a:7–8, 2a:9–10. Where both hold, model the award as the uncontested part plus half the overlap. Use twice the award so no rounding is needed. Prove conservation for bounded claims covering the whole and equal halves for two full claims. Measure the cloak in four equal units of size q. The full claimant keeps the undisputed half. The two minimum sworn shares are three quarters and one quarter, with neither award exceeding its claim. Hold their equal claims and recognized possession fixed. Agreement or testimony removes the oaths without altering the half shares. Use twice the assessed value as in the cloak case. Under the first proposed reading, ordinary speech might call sight alone a find. For this argument require taking possession to support the full claim, excluding the sight-only inference. The verse requires coming into one’s hands. The colloquial use can include merely seeing. Their extensions diverge precisely on sight without possession. The first explanation uses the surplus wording to exclude acquisition by sight. Repeated speaker introductions suggest two cases, a find and a purchase, ascribed to Rav Pappa, alternatively Rav Shimi bar Ashi, or transmitted anonymously. A separate purchase case admits an independent basis of title even when the sight-only find fails. -/
namespace Talmud.HoldingTheCloakAndSharingTheOverlap
open Catalog

set_option maxRecDepth 4096

def paragraph1 : List String := ["מתני׳", "שנים", "אוחזין", "בטלית", "זה", "אומר", "אני", "מצאתיה", "וזה", "אומר", "אני", "מצאתיה", "זה", "אומר", "כולה", "שלי", "וזה", "אומר", "כולה", "שלי", "זה", "ישבע", "שאין", "לו", "בה", "פחות", "מחציה", "וזה", "ישבע", "שאין", "לו", "בה", "פחות", "מחציה", "ויחלוקו"]
def paragraph2 : List String := ["זה", "אומר", "כולה", "שלי", "וזה", "אומר", "חציה", "שלי", "האומר", "כולה", "שלי", "ישבע", "שאין", "לו", "בה", "פחות", "משלשה", "חלקים", "והאומר", "חציה", "שלי", "ישבע", "שאין", "לו", "בה", "פחות", "מרביע", "זה", "נוטל", "שלשה", "חלקים", "וזה", "נוטל", "רביע"]
def paragraph3 : List String := ["היו", "שנים", "רוכבין", "על", "גבי", "בהמה", "או", "שהיה", "אחד", "רוכב", "ואחד", "מנהיג", "זה", "אומר", "כולה", "שלי", "וזה", "אומר", "כולה", "שלי", "זה", "ישבע", "שאין", "לו", "בה", "פחות", "מחציה", "וזה", "ישבע", "שאין", "לו", "בה", "פחות", "מחציה", "ויחלוקו"]
def paragraph4 : List String := ["בזמן", "שהם", "מודים", "או", "שיש", "להן", "עדים", "חולקין", "בלא", "שבועה:"]
def paragraph5 : List String := ["גמ׳", "למה", "לי", "למתנא", "זה", "אומר", "אני", "מצאתיה", "וזה", "אומר", "אני", "מצאתיה", "זה", "אומר", "כולה", "שלי", "וזה", "אומר", "כולה", "שלי", "ליתני", "חדא", "חדא", "קתני", "זה", "אומר", "אני", "מצאתיה", "וכולה", "שלי", "וזה", "אומר", "אני", "מצאתיה", "וכולה", "שלי"]
def paragraph6 : List String := ["וליתני", "אני", "מצאתיה", "ואנא", "ידענא", "דכולה", "שלי", "אי", "תנא", "אני", "מצאתיה", "הוה", "אמינא", "מאי", "מצאתיה", "ראיתיה", "אע\"ג", "דלא", "אתאי", "לידיה", "בראיה", "בעלמא", "קני", "תנא", "כולה", "שלי", "דבראיה", "לא", "קני"]
def paragraph7 : List String := ["ומי", "מצית", "אמרת", "מאי", "מצאתיה", "ראיתיה", "והא", "אמר", "רבנאי", "(דברים", "כב,", "ג)", "ומצאתה", "דאתאי", "לידיה", "משמע"]
def paragraph8 : List String := ["אין", "ומצאתה", "דקרא", "דאתא", "לידיה", "משמע", "ומיהו", "תנא", "לישנא", "דעלמא", "נקט", "ומדחזי", "ליה", "אמר", "אנא", "אשכחית", "ואע\"ג", "דלא", "אתאי", "לידיה", "בראיה", "בעלמא", "קני", "תני", "כולה", "שלי", "דבראיה", "בעלמא", "לא", "קני", "לה"]
def paragraph9 : List String := ["וליתני", "כולה", "שלי", "ולא", "בעי", "אני", "מצאתיה", "אי", "תני", "כולה", "שלי", "הוה", "אמינא", "בעלמא", "דקתני", "מצאתיה", "בראיה", "בעלמא", "קני", "תנא", "אני", "מצאתיה", "והדר", "תנא", "כולה", "שלי", "דממשנה", "יתירה", "אשמעינן", "דראיה", "לא", "קני"]
def paragraph10 : List String := ["ומי", "מצית", "אמרת", "חדא", "קתני", "והא", "זה", "וזה", "קתני", "זה", "אומר", "אני", "מצאתיה", "וזה", "אומר", "אני", "מצאתיה", "זה", "אומר", "כולה", "שלי", "וכו'"]
def context2ap11 : List String := ["אמר", "רב", "פפא", "ואיתימא", "רב", "שימי", "בר", "אשי", "ואמרי", "לה", "כדי", "רישא", "במציאה", "וסיפא", "במקח", "וממכר"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10

def overlap (estate a b : Nat) := a + b - estate
def twiceShare (estate a b : Nat) := 2 * (estate - b) + overlap estate a b
def oath (agreement witnesses : Bool) := !(agreement || witnesses)
def finding (scriptural seen held : Bool) := held || (!scriptural && seen)
def claim (found entire : Bool) := found && entire
def pleaded (twoCases byFind held bought : Bool) :=
  if twoCases && !byFind then bought else held

def inPassage (p : Person) : Bool :=
  if p = «ravnai» then decide ((words.drop 186).take 2 = ["אמר", "רבנאי"]) else
  if p = «rav-pappa» then decide ((context2ap11.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rav-shimi-b-ashi» then decide ((context2ap11.drop 3).take 5 = ["ואיתימא", "רב", "שימי", "בר", "אשי"]) else
  false

theorem equalClaims (total a b : Nat) :
    ((words.drop 1).take 3 = ["שנים", "אוחזין", "בטלית"] ∧
     (words.drop 12).take 8 = ["זה", "אומר", "כולה", "שלי", "וזה", "אומר", "כולה", "שלי"] ∧
     (words.drop 29).take 6 = ["שאין", "לו", "בה", "פחות", "מחציה", "ויחלוקו"]) ∧
    (a ≤ total → b ≤ total → total ≤ a+b → twiceShare total a b + twiceShare total b a = 2*total ∧ twiceShare total total total = total) := by
  refine ⟨by decide, ?_⟩
  unfold twiceShare overlap
  omega

theorem partialClaim (q : Nat) :
    ((words.drop 35).take 8 = ["זה", "אומר", "כולה", "שלי", "וזה", "אומר", "חציה", "שלי"] ∧
     (words.drop 62).take 7 = ["זה", "נוטל", "שלשה", "חלקים", "וזה", "נוטל", "רביע"]) ∧
    (overlap (4*q) (4*q) (2*q) = 2*q ∧ twiceShare (4*q) (4*q) (2*q) = 2*(3*q) ∧ twiceShare (4*q) (2*q) (4*q) = 2*q ∧ 3*q ≤ 4*q ∧ q ≤ 2*q) := by
  refine ⟨by decide, ?_⟩
  unfold twiceShare overlap
  omega

theorem animal (value : Nat) (agree witnesses : Bool) :
    ((words.drop 69).take 12 = ["היו", "שנים", "רוכבין", "על", "גבי", "בהמה", "או", "שהיה", "אחד", "רוכב", "ואחד", "מנהיג"] ∧
     (words.drop 104).take 10 = ["בזמן", "שהם", "מודים", "או", "שיש", "להן", "עדים", "חולקין", "בלא", "שבועה:"]) ∧
    (twiceShare value value value = value ∧ (oath agree witnesses = false ↔ agree = true ∨ witnesses = true)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · unfold twiceShare overlap
    omega
  · cases agree <;> cases witnesses <;> decide

theorem combined (seen held : Bool) :
    ((words.drop 136).take 8 = ["חדא", "קתני", "זה", "אומר", "אני", "מצאתיה", "וכולה", "שלי"] ∧
     (words.drop 173).take 6 = ["תנא", "כולה", "שלי", "דבראיה", "לא", "קני"]) ∧
    ((claim (finding false seen held) held = true ↔ held = true) ∧ claim (finding false true false) false = false) := by
  refine ⟨by decide, ?_⟩
  cases seen <;> cases held <;> decide

theorem language (seen held : Bool) :
    (inPassage «ravnai» = true ∧
     (words.drop 191).take 4 = ["ומצאתה", "דאתאי", "לידיה", "משמע"] ∧
     (words.drop 201).take 5 = ["ומיהו", "תנא", "לישנא", "דעלמא", "נקט"]) ∧
    (finding true seen held ≠ finding false seen held ↔ seen = true ∧ held = false) := by
  refine ⟨by decide, ?_⟩
  cases seen <;> cases held <;> decide

theorem repetition (held bought : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (context2ap11.drop 8).take 8 = ["ואמרי", "לה", "כדי", "רישא", "במציאה", "וסיפא", "במקח", "וממכר"] ∧
     (words.drop 252).take 6 = ["דממשנה", "יתירה", "אשמעינן", "דראיה", "לא", "קני"] ∧
     (words.drop 263).take 4 = ["והא", "זה", "וזה", "קתני"]) ∧
    (finding false true false = true ∧ finding true true false = false ∧ (pleaded true false held bought ≠ pleaded false false held bought ↔ held ≠ bought) ∧ pleaded true true held bought = held) := by
  refine ⟨by decide, ?_⟩
  cases held <;> cases bought <;> decide

end Talmud.HoldingTheCloakAndSharingTheOverlap
