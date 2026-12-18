import VerifiedTalmud.Catalog
/-! 17a:16. Joshua addresses Moses concerning Eldad and Medad in the preceding exchange. Model public tasks as using time available for prophecy, with cessation at zero remaining time. The quantitative model only expresses the proposed mechanism. It supplies no historical measurement of the burden. -/
namespace Talmud.JoshuaAndTheBurdenOfPublicNeeds
open Catalog

def words : List String := ["מאי", "כלאם", "א\"ל", "הטל", "עליהן", "צרכי", "ציבור", "והן", "כלין", "מאיליהן:"]

abbrev free1586 (capacity duties : Nat) := capacity - duties
def inPassage (p : Person) : Bool := [«joshua»,«moses»,«eldad-and-medad»].contains p

theorem textualCase (c d : Nat) :
    (inPassage «joshua» = true ∧
     inPassage «moses» = true ∧
     inPassage «eldad-and-medad» = true ∧
     (words.drop 0).take 10 = ["מאי", "כלאם", "א\"ל", "הטל", "עליהן", "צרכי", "ציבור", "והן", "כלין", "מאיליהן:"]) ∧
    (free1586 c d = 0 ↔ c ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold free1586
  omega

theorem consequence (c d n : Nat) :
    (inPassage «joshua» = true ∧
     inPassage «moses» = true ∧
     inPassage «eldad-and-medad» = true ∧
     (words.drop 3).take 7 = ["הטל", "עליהן", "צרכי", "ציבור", "והן", "כלין", "מאיליהן:"]) ∧
    (free1586 c (d+n) = 0 ↔ free1586 c d ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold free1586
  omega

end Talmud.JoshuaAndTheBurdenOfPublicNeeds
