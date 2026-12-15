import VerifiedTalmud.Catalog
/-! 22b:2–5. Hold ordinary damage liability fixed absent a superseding personal penalty. Initially assume one owner. Compare the hypothetical limitation with the stated application even across owners. -/
namespace Talmud.DifferentOwnersAndConcurrentLiability
open Catalog

def paragraph2 : List String := ["תא", "שמע", "המדליק", "את", "הגדיש", "והיה", "גדי", "כפות", "לו", "ועבד", "סמוך", "לו", "ונשרף", "עמו", "חייב", "עבד", "כפות", "לו", "וגדי", "סמוך", "לו", "ונשרף", "עמו", "פטור"]
def paragraph3 : List String := ["בשלמא", "למ\"ד", "אשו", "משום", "חציו", "משום", "הכי", "פטור", "אלא", "למאן", "דאמר", "אשו", "משום", "ממונו", "אמאי", "פטור", "אילו", "קטל", "תוריה", "עבדא", "הכי", "נמי", "דלא", "מיחייב"]
def paragraph4 : List String := ["אמר", "לך", "רבי", "שמעון", "בן", "לקיש", "הכא", "במאי", "עסקינן", "כשהצית", "בגופו", "של", "עבד", "דקם", "ליה", "בדרבה", "מיניה"]
def paragraph5 : List String := ["אי", "הכי", "מאי", "למימרא", "לא", "צריכא", "בגדי", "דחד", "ועבד", "דחד"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev payment (personalLiability separateOwners exceptionForOthers : Bool) := !personalLiability || (separateOwners && exceptionForOthers)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 50).take 4 = ["רבי", "שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 9 = ["עבד", "כפות", "לו", "וגדי", "סמוך", "לו", "ונשרף", "עמו", "פטור"] ∧
     (words.drop 48).take 6 = ["אמר", "לך", "רבי", "שמעון", "בן", "לקיש"] ∧
     (words.drop 61).take 4 = ["דקם", "ליה", "בדרבה", "מיניה"]) ∧
    (payment p false false = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 69).take 6 = ["לא", "צריכא", "בגדי", "דחד", "ועבד", "דחד"]) ∧
    (payment true s true ≠ payment true s false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DifferentOwnersAndConcurrentLiability
