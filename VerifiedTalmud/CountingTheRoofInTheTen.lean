import VerifiedTalmud.Catalog
/-! 5b:7. Use handbreadths. Ten clear handbreadths meet the proposed total under any nonnegative roof thickness. Only a short interior with enough roofing to cover the deficit separates the two readings. The question itself leaves the choice open. -/
namespace Talmud.CountingTheRoofInTheTen
open Catalog

def words : List String := ["וממאי", "דחללה", "עשרה", "בר", "מסככה", "אימא", "בהדי", "סככה"]

abbrev clear286 (inside : Nat) := 10 ≤ inside
abbrev total286 (inside roof : Nat) := 10 ≤ inside + roof

theorem textualCase (h r : Nat) :
    ((words.drop 1).take 4 = ["דחללה", "עשרה", "בר", "מסככה"] ∧
     (words.drop 5).take 3 = ["אימא", "בהדי", "סככה"]) ∧
    (clear286 h → total286 h r) := by
  refine ⟨by decide, ?_⟩
  unfold clear286 total286
  omega

theorem consequence (h r : Nat) :
    ((words.drop 5).take 3 = ["אימא", "בהדי", "סככה"]) ∧
    ((total286 h r ∧ ¬ clear286 h) ↔ h < 10 ∧ 10 - h ≤ r) := by
  refine ⟨by decide, ?_⟩
  unfold total286 clear286
  omega

end Talmud.CountingTheRoofInTheTen
