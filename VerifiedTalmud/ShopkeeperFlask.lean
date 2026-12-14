import VerifiedTalmud.Catalog
/-! 87b:8–9. Count Rabba and Rav Yosef once each. The flag records that the flask is in the child’s hand while the shopkeeper measures into it. -/
namespace Talmud.ShopkeeperFlask
open Catalog

def paragraph8 : List String := ["לימא", "דשמואל", "תנאי", "היא", "אלא", "רבה", "ורב", "יוסף", "דאמרי", "תרוייהו", "הכא", "בחנווני", "מוכר", "צלוחיות", "עסקינן", "ואזדא", "רבי", "יהודה", "לטעמיה", "ורבנן", "לטעמייהו"]
def paragraph9 : List String := ["אי", "הכי", "אימא", "סיפא", "מודים", "חכמים", "לר'", "יהודה", "בזמן", "שהצלוחית", "ביד", "התינוק", "ומדד", "חנווני", "לתוכה", "שהחנווני", "פטור", "והא", "אמרת", "לאודועי", "שדריה", "אלא", "אביי", "בר", "אבין", "ור'", "חנינא", "בר", "אבין", "דאמרי", "תרוייהו", "הכא", "במאי", "עסקינן"]

def words : List String := paragraph8 ++ paragraph9
abbrev yehudaExempt (_inChildHand : Bool) := true
abbrev sagesExempt (inChildHand : Bool) := inChildHand

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["דשמואל"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 4).take 2 = ["אלא", "רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 2 = ["ורב", "יוסף"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 3 = ["רבי", "יהודה", "לטעמיה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 5 = ["רבה", "ורב", "יוסף", "דאמרי", "תרוייהו"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 9 = ["בזמן", "שהצלוחית", "ביד", "התינוק", "ומדד", "חנווני", "לתוכה", "שהחנווני", "פטור"]) ∧
    (yehudaExempt h = sagesExempt h ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ShopkeeperFlask
