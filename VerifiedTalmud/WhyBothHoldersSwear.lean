import VerifiedTalmud.Catalog
/-! 2b:1–2, 2b:3, 2b:4–6, 2b:7–9, 2b:14. Rav Pappa, alternatively Rav Shimi bar Ashi, distinguishes finding from buying. One claimant rationalizes taking a share because the other incurred no expense, the other because both paid. Either excuse can occur without its counterpart. Presume receipt from a lone payer would identify the buyer. Here both paid and the seller cannot recall which payment was willing. Joint lifting permits half for each. With a positive even resource, both sworn lower bounds fit while two oaths to the entire item could not. The test concerns unavoidable falsehood alone. Assume at least one holder. The demand for proof from an outsider distinguishes sole possession from joint possession, where the mishna can divide with oaths. Sumakhos’s division without an oath needs a separate explanation. Under Rabba bar Rav Huna’s broad reading of Sumakhos the argument extends even to confident claimants. The answer adds a separate rabbinic safeguard against grabbing a cloak. -/
namespace Talmud.WhyBothHoldersSwear
open Catalog

def paragraph1 : List String := ["דאי", "תנא", "מציאה", "הוה", "אמינא", "מציאה", "הוא", "דרמו", "רבנן", "שבועה", "עליה", "משום", "דמורי", "ואמר", "חבראי", "לאו", "מידי", "חסר", "בה", "איזל", "אתפיס", "ואתפליג", "בהדיה", "אבל", "מקח", "וממכר", "דליכא", "למימר", "הכי", "אימא", "לא"]
def paragraph2 : List String := ["ואי", "תנא", "מקח", "וממכר", "הוא", "דרמו", "רבנן", "שבועה", "עליה", "משום", "דמורי", "ואמר", "חבראי", "דמי", "קא", "יהיב", "ואנא", "דמי", "קא", "יהיבנא", "השתא", "דצריכא", "לדידי", "אשקליה", "אנא", "וחבראי", "ליזיל", "לטרח", "ליזבן", "אבל", "מציאה", "דליכא", "למימר", "הכי", "אימא", "לא", "צריכא"]
def paragraph3 : List String := ["מקח", "וממכר", "ולחזי", "זוזי", "ממאן", "נקט", "לא", "צריכא", "דנקט", "מתרוייהו", "מחד", "מדעתיה", "ומחד", "בע\"כ", "ולא", "ידענא", "מי", "הוא", "מדעתיה", "ומי", "הוא", "בעל", "כורחיה"]
def paragraph4 : List String := ["לימא", "מתני'", "דלא", "כבן", "ננס", "דאי", "בן", "ננס", "האמר"]
def paragraph5 : List String := ["כיצד", "אלו", "ואלו", "באין", "לידי", "שבועת", "שוא"]
def paragraph6 : List String := ["אפילו", "תימא", "בן", "ננס", "התם", "ודאי", "איכא", "שבועת", "שוא", "הכא", "איכא", "למימר", "דליכא", "שבועת", "שוא", "אימור", "דתרוייהו", "בהדי", "הדדי", "אגבהוה"]
def paragraph7 : List String := ["לימא", "מתני'", "דלא", "כסומכוס", "דאי", "כסומכוס", "האמר", "ממון", "המוטל", "בספק", "חולקין", "בלא", "שבועה"]
def paragraph8 : List String := ["ואלא", "מאי", "רבנן", "הא", "אמרי", "המע\"ה"]
def paragraph9 : List String := ["האי", "מאי", "אא\"ב", "רבנן", "התם", "דלא", "תפסי", "תרוייהו", "אמרו", "רבנן", "המוציא", "מחבירו", "עליו", "הראיה", "הכא", "דתרוייהו", "תפסי", "[פלגי]", "לה", "בשבועה"]
def paragraph14 : List String := ["ולאו", "קל", "וחומר", "הוא", "ומה", "התם", "דאיכא", "דררא", "דממונא", "למר", "ואיכא", "דררא", "דממונא", "למר"]
def context2ap11 : List String := ["אמר", "רב", "פפא", "ואיתימא", "רב", "שימי", "בר", "אשי", "ואמרי", "לה", "כדי", "רישא", "במציאה", "וסיפא", "במקח", "וממכר"]
def context2ap12 : List String := ["וצריכא"]
def context2bp12 : List String := ["ולרבה", "בר", "רב", "הונא", "דאמר", "אמר", "סומכוס", "אפילו", "ברי", "וברי", "מאי", "איכא", "למימר"]
def context3ap1 : List String := ["ואיכא", "למימר", "כולה", "למר", "ואיכא", "למימר", "כולה", "למר", "אמר", "סומכוס", "ממון", "המוטל", "בספק", "חולקין", "בלא", "שבועה", "הכא", "דליכא", "דררא", "דממונא", "דאיכא", "למימר", "דתרוייהו", "היא", "לא", "כ\"ש"]
def context3ap2 : List String := ["אפילו", "תימא", "סומכוס", "שבועה", "זו", "מדרבנן", "היא", "כדרבי", "יוחנן", "דאמר", "ר'", "יוחנן", "שבועה", "זו", "תקנת", "חכמים", "היא", "שלא", "יהא", "כל", "אחד", "ואחד", "הולך", "ותוקף", "בטליתו", "של", "חבירו", "ואומר", "שלי", "הוא"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph14

def excuse (purchase noExpenditure equalBids : Bool) :=
  if purchase then equalBids else noExpenditure
def identifiable (bothPaid knowsWilling : Bool) := !bothPaid || knowsWilling
def falseUnavoidable (resource minimum : Nat) := resource < 2 * minimum
def burden (firstHolds secondHolds : Bool) := firstHolds != secondHolds
def requireOath (underlying safeguard : Bool) := underlying || safeguard

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context2ap11.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rav-shimi-b-ashi» then decide ((context2ap11.drop 3).take 5 = ["ואיתימא", "רב", "שימי", "בר", "אשי"]) else
  if p = «rabbi-shimon-b-nannas» then decide ((words.drop 107).take 4 = ["אפילו", "תימא", "בן", "ננס"]) else
  if p = «sumkhos» then decide ((words.drop 129).take 2 = ["דלא", "כסומכוס"]) else
  if p = «rabbah-b-rav-huna» then decide ((context2bp12.drop 0).take 4 = ["ולרבה", "בר", "רב", "הונא"]) else
  false

theorem bothCases (free bids : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (context2ap12.drop 0).take 1 = ["וצריכא"] ∧
     (words.drop 14).take 5 = ["חבראי", "לאו", "מידי", "חסר", "בה"] ∧
     (words.drop 43).take 8 = ["חבראי", "דמי", "קא", "יהיב", "ואנא", "דמי", "קא", "יהיבנא"]) ∧
    ((excuse false free bids ≠ excuse true free bids ↔ free ≠ bids) ∧ excuse false true false = true ∧ excuse true false true = true) := by
  refine ⟨by decide, ?_⟩
  cases free <;> cases bids <;> decide

theorem seller (both recalled : Bool) :
    ((words.drop 76).take 6 = ["דנקט", "מתרוייהו", "מחד", "מדעתיה", "ומחד", "בע\"כ"] ∧
     (words.drop 82).take 5 = ["ולא", "ידענא", "מי", "הוא", "מדעתיה"]) ∧
    (identifiable both recalled = false ↔ both = true ∧ recalled = false) := by
  refine ⟨by decide, ?_⟩
  cases both <;> cases recalled <;> decide

theorem oaths (half : Nat) :
    (inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 91).take 5 = ["לימא", "מתני'", "דלא", "כבן", "ננס"] ∧
     (words.drop 100).take 7 = ["כיצד", "אלו", "ואלו", "באין", "לידי", "שבועת", "שוא"] ∧
     (words.drop 122).take 5 = ["אימור", "דתרוייהו", "בהדי", "הדדי", "אגבהוה"]) ∧
    (0 < half → ¬ falseUnavoidable (2*half) half ∧ falseUnavoidable (2*half) (2*half)) := by
  refine ⟨by decide, ?_⟩
  unfold falseUnavoidable
  omega

theorem possession (a b : Bool) :
    (inPassage «sumkhos» = true ∧
     (words.drop 134).take 6 = ["ממון", "המוטל", "בספק", "חולקין", "בלא", "שבועה"] ∧
     (words.drop 143).take 3 = ["הא", "אמרי", "המע\"ה"] ∧
     (words.drop 160).take 6 = ["הכא", "דתרוייהו", "תפסי", "[פלגי]", "לה", "בשבועה"]) ∧
    ((a || b) = true → (burden a b = false ↔ a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem safeguard (guardRule base : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (context3ap1.drop 20).take 6 = ["דאיכא", "למימר", "דתרוייהו", "היא", "לא", "כ\"ש"] ∧
     (context3ap2.drop 12).take 5 = ["שבועה", "זו", "תקנת", "חכמים", "היא"] ∧
     (words.drop 166).take 4 = ["ולאו", "קל", "וחומר", "הוא"] ∧
     (words.drop 172).take 4 = ["דאיכא", "דררא", "דממונא", "למר"]) ∧
    (requireOath false guardRule = guardRule ∧ (requireOath base true ≠ requireOath base false ↔ base = false)) := by
  refine ⟨by decide, ?_⟩
  cases guardRule <;> cases base <;> decide

end Talmud.WhyBothHoldersSwear
