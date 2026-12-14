import VerifiedTalmud.Catalog
/-! 21a:18. Suppose the four hundred are divided into two groups with each youth counted once. The text does not describe such a division. The statement applies the description to all of them. -/
namespace Talmud.DavidFourHundredYouths
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "ארבע", "מאות", "ילדים", "היו", "לו", "לדוד", "וכולן", "בני", "יפת", "תואר", "היו", "ומגדלי", "בלוריות", "היו", "וכולן", "יושבין", "בקרונות", "של", "זהב", "ומהלכין", "בראשי", "גייסות", "היו", "והם", "היו", "בעלי", "אגרופין", "של", "בית", "דוד"]

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "ארבע"]) else
  if p = «king-david» then decide ((words.drop 10).take 1 = ["לדוד"]) else
  false

theorem textualCase (c a b : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 5).take 6 = ["ארבע", "מאות", "ילדים", "היו", "לו", "לדוד"]) ∧
    (c = 400 → a + b = c → 200 ≤ a ∨ 200 ≤ b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c y : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 11).take 5 = ["וכולן", "בני", "יפת", "תואר", "היו"]) ∧
    (c = 400 → y = c → c - y = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DavidFourHundredYouths
