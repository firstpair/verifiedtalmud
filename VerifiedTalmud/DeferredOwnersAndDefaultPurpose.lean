import VerifiedTalmud.Catalog
/-! 64a:8–10. The group report transmitted by Hiyya bar Gamda preserves the Paschal designation for owners deferred to the second Passover. Redirected means explicitly offered for another purpose. Compare the two hypotheses outside the normal time. Neither hypothesis settles the issue by itself. -/
namespace Talmud.DeferredOwnersAndDefaultPurpose
open Catalog

def paragraph8 : List String := ["ובמועד", "לשמו", "פטור", "וכו':", "טעמא", "דשלא", "לשמו", "הא", "סתמא", "פטור"]
def paragraph9 : List String := ["אמאי", "פסח", "בשאר", "ימות", "השנה", "שלמים", "הוי", "שמעת", "מינה", "פסח", "בשאר", "ימות", "השנה", "בעי", "עקירה"]
def paragraph10 : List String := ["אמר", "ר'", "חייא", "בר", "גמדא", "נזרקה", "מפי", "חבורה", "ואמרו", "כגון", "שהיו", "בעלים", "טמאי", "מת", "ונדחין", "לפסח", "שני", "דסתמיה", "לשום", "פסח", "קאי:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev remainsPaschal (general deferred redirected : Bool) := (general || deferred) && !redirected

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hiyya-b-gamda» then decide ((words.drop 26).take 4 = ["ר'", "חייא", "בר", "גמדא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-hiyya-b-gamda» = true ∧
     (words.drop 7).take 3 = ["הא", "סתמא", "פטור"] ∧
     (words.drop 34).take 12 = ["כגון", "שהיו", "בעלים", "טמאי", "מת", "ונדחין", "לפסח", "שני", "דסתמיה", "לשום", "פסח", "קאי:"]) ∧
    (remainsPaschal true true r = remainsPaschal false true r ∧ remainsPaschal false true false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d r : Bool) :
    (inPassage «rabbi-hiyya-b-gamda» = true ∧
     (words.drop 17).take 8 = ["שמעת", "מינה", "פסח", "בשאר", "ימות", "השנה", "בעי", "עקירה"] ∧
     (words.drop 42).take 4 = ["דסתמיה", "לשום", "פסח", "קאי:"]) ∧
    (remainsPaschal true d r ≠ remainsPaschal false d r ↔ d = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.DeferredOwnersAndDefaultPurpose
