import VerifiedTalmud.Catalog
import VerifiedTalmud.MajorityCoverage
/-! 45a:6. Represent the aligned size comparison in common units. The covered portion cannot exceed the opening and the opening is smaller than the fixed threshold. Rabbi Elazar’s answer follows in 45a:7. Use the following paragraph’s strict majority test for a nonempty opening. Compare full coverage with zero coverage. -/
namespace Talmud.WhyAnIssarDoesNotScaleToBirds
open Catalog

def words : List String := ["בעופא", "מאי"]

abbrev relative1629 (c n : Nat) := Talmud.MajorityCoverage.majority «rabbi-elazar-b-pedat» c n
def inPassage (p : Person) : Bool := [«rabbi-elazar-b-pedat»].contains p

theorem textualCase (c n coin : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 2 = ["בעופא", "מאי"]) ∧
    (c ≤ n → n < coin → ¬ coin ≤ c) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n coin : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 2 = ["בעופא", "מאי"]) ∧
    (0 < n → n < coin → relative1629 n n ∧ ¬ relative1629 0 n ∧ n < coin) := by
  refine ⟨by decide, ?_⟩
  simp [relative1629,Talmud.MajorityCoverage.majority]
  omega

end Talmud.WhyAnIssarDoesNotScaleToBirds
