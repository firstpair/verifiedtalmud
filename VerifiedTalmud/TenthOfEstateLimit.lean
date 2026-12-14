import VerifiedTalmud.Catalog
/-! 52b:12. Use whole units and integer division for the tenth of the estate. An illustrative estate value, not one stated in the text. -/
namespace Talmud.TenthOfEstateLimit
open Catalog

def words : List String := ["הא", "קא", "משמע", "לן", "דנלבשה", "וניכסה", "וניתיב", "לה", "מידי", "כי", "היכי", "דקפצי", "עלה", "ואתו", "נסבי", "לה", "ועד", "כמה", "אביי", "ורבא", "דאמרי", "תרוייהו", "עד", "לעישור", "נכסי"]

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 18).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 19).take 1 = ["ורבא"]) else
  false

theorem textualCase (d e : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 3 = ["עד", "לעישור", "נכסי"]) ∧
    (d ≤ e / 10 → 10*d ≤ e) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 4 = ["אביי", "ורבא", "דאמרי", "תרוייהו"]) ∧
    (e = 100 → e / 10 = 10) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TenthOfEstateLimit
