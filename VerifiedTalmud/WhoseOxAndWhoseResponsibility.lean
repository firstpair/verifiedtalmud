import VerifiedTalmud.Catalog
/-! 13b:10–11, 13b:16–17, 13b:22–23, 13b:24, 13b:25. Assume it was the ownerless ox that inflicted damage. Taking it by first possession is a separate route that fails when someone else has already acquired it. Compare Rav Ḥisda’s report of Avimi with Rabbi Elazar on eating and trampling. Exclude the tortfeasor’s exclusive premises first. Of the four custodians take the borrower. If the borrower was already responsible for outward damage to strangers, the lender can raise that same undertaking against this demand. Assume full custodial liability for this loss and an even damage valuation. Half damages leave an unpaid balance equal to the amount tendered. Return to the lender’s ox. Safekeeping of its body was accepted, prevention of damage by it was not. Only the second undertaking would supply the defense modeled here. -/
namespace Talmud.WhoseOxAndWhoseResponsibility
open Catalog

def paragraph10 : List String := ["במתניתא", "תנא", "פרט", "לנכסי", "הפקר", "ה\"ד", "אילימא", "דנגח", "תורא", "דידן", "לתורא", "דהפקר", "מאן", "תבע", "ליה", "אלא", "דנגח", "תורא", "דהפקר", "לתורא", "דידן"]
def paragraph11 : List String := ["ליזיל", "וליתיה", "בשקדם", "וזכה", "בו", "אחר"]
def paragraph16 : List String := ["חוץ", "מרשות", "המיוחדת", "למזיק:", "דאמר", "ליה", "תורך", "ברשותי", "מאי", "בעי:"]
def paragraph17 : List String := ["ורשות", "הניזק", "והמזיק:"]
def paragraph22 : List String := ["אמר", "מר", "כשהזיק", "חב", "המזיק", "להביא", "שומר", "חנם", "והשואל", "נושא", "שכר", "והשוכר", "היכי", "דמי"]
def paragraph23 : List String := ["אילימא", "דאזקיה", "תורא", "דמשאיל", "לתורא", "דשואל", "לימא", "ליה", "אילו", "אזיק", "בעלמא", "בעית", "לשלומי", "את", "השתא", "דאזקיה", "לתורא", "דידך", "בעינא", "לשלומי"]
def paragraph24 : List String := ["אלא", "דאזקיה", "תורא", "דשואל", "לתורא", "דמשאיל", "לימא", "ליה", "אילו", "איתזק", "מעלמא", "בעית", "לשלומי", "כוליה", "תורא", "השתא", "דאזקיה", "תורא", "דידך", "פלגא", "ניזקא", "הוא", "דמשלמת", "לי"]
def paragraph25 : List String := ["לעולם", "דאזקיה", "תורא", "דמשאיל", "לתורא", "דשואל", "והכא", "במאי", "עסקינן", "שקבל", "עליו", "שמירת", "גופו"]
def context13bp18 : List String := ["אמר", "רב", "חסדא", "אמר", "אבימי", "חצר", "השותפין", "חייב", "בה", "על", "השן", "ועל", "הרגל", "והכי", "קאמר", "חוץ", "מרשות", "המיוחדת", "למזיק", "דפטור", "ורשות", "הניזק", "והמזיק", "כשהזיק", "חב", "המזיק"]
def context13bp19 : List String := ["ור'", "אלעזר", "אמר", "פטור", "על", "השן", "ועל", "הרגל", "והכי", "קאמר", "חוץ", "מרשות", "המיוחדת", "למזיק", "ורשות", "הניזק", "והמזיק", "נמי", "פטור", "וכשהזיק", "חב", "המזיק", "לאתויי", "קרן"]
def context14ap1 : List String := ["ולא", "קבל", "עליו", "שמירת", "נזקיו"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph16 ++ paragraph17 ++ paragraph22 ++ paragraph23 ++ paragraph24 ++ paragraph25

def takeByFinding (unowned earlierClaim : Bool) := unowned && !earlierClaim
def grazingLiability (exclusive shared avimi : Bool) := !exclusive && (!shared || avimi)
def ownerDefense (guardsOutward : Bool) := guardsOutward
def narrowDuty (body outward : Bool) := body && !outward
def custodialCost (full : Bool) (half : Nat) := if full then 2*half else half

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context13bp18.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «avimi» then decide ((context13bp18.drop 3).take 2 = ["אמר", "אבימי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context13bp19.drop 1).take 2 = ["אלעזר", "אמר"]) else
  false

theorem anotherAcquirer (prior : Bool) :
    ((words.drop 2).take 3 = ["פרט", "לנכסי", "הפקר"] ∧
     (words.drop 23).take 4 = ["בשקדם", "וזכה", "בו", "אחר"]) ∧
    ((takeByFinding true prior = false ↔ prior = true) ∧ takeByFinding false prior = false) := by
  refine ⟨by decide, ?_⟩
  cases prior <;> decide

theorem twoDomains (own common : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «avimi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 33).take 4 = ["תורך", "ברשותי", "מאי", "בעי:"] ∧
     (words.drop 37).take 3 = ["ורשות", "הניזק", "והמזיק:"]) ∧
    ((grazingLiability own common true ≠ grazingLiability own common false ↔ own = false ∧ common = true)) := by
  refine ⟨by decide, ?_⟩
  cases own <;> cases common <;> decide

theorem outwardDuty (duty : Bool) :
    ((words.drop 45).take 7 = ["להביא", "שומר", "חנם", "והשואל", "נושא", "שכר", "והשוכר"] ∧
     (words.drop 62).take 6 = ["אילו", "אזיק", "בעלמא", "בעית", "לשלומי", "את"]) ∧
    ((ownerDefense duty = true ↔ duty = true) ∧ ownerDefense false = false) := by
  refine ⟨by decide, ?_⟩
  cases duty <;> decide

theorem reverse (n : Nat) :
    ((words.drop 74).take 6 = ["אלא", "דאזקיה", "תורא", "דשואל", "לתורא", "דמשאיל"] ∧
     (words.drop 93).take 5 = ["פלגא", "ניזקא", "הוא", "דמשלמת", "לי"]) ∧
    (0 < n → custodialCost true n - custodialCost false n = n ∧ custodialCost false n < custodialCost true n) := by
  refine ⟨by decide, ?_⟩
  simp [custodialCost] <;> omega

theorem twoDuties (body outward : Bool) :
    ((context14ap1.drop 0).take 5 = ["ולא", "קבל", "עליו", "שמירת", "נזקיו"] ∧
     (words.drop 98).take 6 = ["לעולם", "דאזקיה", "תורא", "דמשאיל", "לתורא", "דשואל"] ∧
     (words.drop 107).take 4 = ["שקבל", "עליו", "שמירת", "גופו"]) ∧
    ((narrowDuty body outward = true ↔ body = true ∧ ownerDefense outward = false) ∧ narrowDuty true true = false) := by
  refine ⟨by decide, ?_⟩
  cases body <;> cases outward <;> decide

end Talmud.WhoseOxAndWhoseResponsibility
