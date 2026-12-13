import VerifiedTalmud.Catalog
/-! 21b:14–15. Compare a test allowing an exception for an entire creature with a plain minimum test. On a common abstract scale they disagree only for a whole unit below the threshold. The actual measures of quantity and value are distinct. For a positive perutah threshold in smaller units, two separate items may each fall short even when their combined value reaches it. For a fixed first value, the second lies in an exact half-open interval. -/
namespace Talmud.AkivaAndTheTwoProposedExceptions
open Catalog

def paragraph14 : List String := ["אמרו", "לו", "לרבי", "עקיבא", "היכן", "מצינו", "כו':", "ולא", "והרי", "נמלה", "בריה", "שאני"]
def paragraph15 : List String := ["והרי", "הקדש", "הא", "בעינן", "שוה", "פרוטה"]

def words : List String := paragraph14 ++ paragraph15
def sizeCase (whole : Bool) (amount minimum : Nat) := whole || decide (minimum ≤ amount)
def valueCase (amount minimum : Nat) := decide (minimum ≤ amount)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 2 = ["לרבי", "עקיבא"]) else
  false

theorem textualCase (w : Bool) (n m : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 4 = ["והרי", "נמלה", "בריה", "שאני"] ∧
     (words.drop 12).take 6 = ["והרי", "הקדש", "הא", "בעינן", "שוה", "פרוטה"]) ∧
    (sizeCase w n m ≠ valueCase n m ↔ w = true ∧ n < m) := by
  refine ⟨by decide, ?_⟩
  cases w <;> simp [sizeCase,valueCase]

theorem consequence (a b p : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 6 = ["והרי", "הקדש", "הא", "בעינן", "שוה", "פרוטה"] ∧
     (words.drop 10).take 2 = ["בריה", "שאני"]) ∧
    (a < p → ((¬ valueCase b p = true ∧ valueCase (a+b) p = true) ↔ p-a ≤ b ∧ b < p)) := by
  refine ⟨by decide, ?_⟩
  simp [valueCase]; omega

end Talmud.AkivaAndTheTwoProposedExceptions
