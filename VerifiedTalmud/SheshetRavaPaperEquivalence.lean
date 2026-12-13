import VerifiedTalmud.Catalog
/-! 78b:4. Represent letter widths and the handling margin in a common unit along one dimension. Equality forces the margin to be twice the difference. In the additive width model no odd number of units can bridge the two doubled widths. -/
namespace Talmud.SheshetRavaPaperEquivalence
open Catalog

def words : List String := ["נייר", "כדי", "לכתוב", "עליו", "קשר", "מוכסין:", "תנא", "כמה", "קשר", "מוכסין", "שתי", "אותיות", "(של", "קשר", "מוכסין)", "ורמינהו", "המוציא", "נייר", "חלק", "אם", "יש", "בו", "כדי", "לכתוב", "שתי", "אותיות", "חייב", "ואם", "לאו", "פטור", "אמר", "רב", "ששת", "מאי", "שתי", "אותיות", "שתי", "אותיות", "של", "קשר", "מוכסין", "רבא", "אמר", "שתי", "אותיות", "דידן", "ובית", "אחיזה", "דהיינו", "קשר", "מוכסין"]

def ticket (large : Nat) := 2 * large
def ordinary (small grip : Nat) := 2 * small + grip

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 32).take 1 = ["ששת"]) else
  if p = «rava» then decide ((words.drop 41).take 1 = ["רבא"]) else
  false

theorem textualCase (small large grip : Nat) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 36).take 5 = ["שתי", "אותיות", "של", "קשר", "מוכסין"] ∧
     (words.drop 43).take 5 = ["שתי", "אותיות", "דידן", "ובית", "אחיזה"]) ∧
    (small ≤ large → (ticket large = ordinary small grip ↔ grip = 2 * (large - small))) := by
  refine ⟨by decide, ?_⟩
  unfold ticket ordinary
  omega

theorem consequence (large small k : Nat) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 30).take 3 = ["אמר", "רב", "ששת"] ∧
     (words.drop 41).take 2 = ["רבא", "אמר"] ∧
     (words.drop 48).take 3 = ["דהיינו", "קשר", "מוכסין"]) ∧
    (ticket large ≠ ordinary small (2*k+1)) := by
  refine ⟨by decide, ?_⟩
  unfold ticket ordinary
  omega

end Talmud.SheshetRavaPaperEquivalence
