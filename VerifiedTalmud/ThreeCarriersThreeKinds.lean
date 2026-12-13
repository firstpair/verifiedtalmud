import VerifiedTalmud.Catalog
/-! 14b:10. The minimum headcount admits three people. A further requirement of uniform contents would exclude the case of three different kinds. The text leaves that question unresolved. Both possible readings exclude a line of fewer than three people, regardless of how many kinds they carry. -/
namespace Talmud.ThreeCarriersThreeKinds
open Catalog

def words : List String := ["גמ׳", "תני", "רב", "יחיאל", "ובלבד", "שלא", "יעשנו", "בשורה", "תנא", "אין", "שורה", "פחותה", "משלשה", "בני", "אדם", "בעי", "רב", "אשי", "תלתא", "גברי", "ותלתא", "מיני", "מאי", "תיקו:"]

def line (separateKinds : Bool) (persons kinds : Nat) := 3 ≤ persons ∧ (separateKinds = false ∨ kinds = 1)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 16).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 9).take 6 = ["אין", "שורה", "פחותה", "משלשה", "בני", "אדם"] ∧
     (words.drop 18).take 6 = ["תלתא", "גברי", "ותלתא", "מיני", "מאי", "תיקו:"]) ∧
    (line false 3 3 ∧ ¬ line true 3 3) := by
  refine ⟨by decide, ?_⟩
  simp [line]

theorem consequence (p k : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 9).take 6 = ["אין", "שורה", "פחותה", "משלשה", "בני", "אדם"]) ∧
    (p < 3 → ¬ line false p k ∧ ¬ line true p k) := by
  refine ⟨by decide, ?_⟩
  unfold line
  omega

end Talmud.ThreeCarriersThreeKinds
