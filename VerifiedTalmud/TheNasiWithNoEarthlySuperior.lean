import VerifiedTalmud.Catalog
/-! 11b:1. Count only human superiors. The passage leaves divine authority outside this count. The baraita applies the same criterion to the nasi. Any positive number of earthly superiors excludes the officeholder from this category. -/
namespace Talmud.TheNasiWithNoEarthlySuperior
open Catalog

def words : List String := ["מה", "להלן", "שאין", "על", "גביו", "אלא", "ה'", "אלהיו", "אף", "נשיא", "שאין", "על", "גביו", "אלא", "ה'", "אלהיו"]

abbrev king625 (above : Nat) := above = 0
abbrev nasi625 (above : Nat) := ¬ 1 ≤ above

theorem textualCase (n : Nat) :
    ((words.drop 0).take 8 = ["מה", "להלן", "שאין", "על", "גביו", "אלא", "ה'", "אלהיו"]) ∧
    (king625 n ↔ n < 1) := by
  refine ⟨by decide, ?_⟩
  unfold king625
  omega

theorem consequence (n : Nat) :
    ((words.drop 8).take 8 = ["אף", "נשיא", "שאין", "על", "גביו", "אלא", "ה'", "אלהיו"]) ∧
    ((nasi625 n ↔ king625 n) ∧ ¬ nasi625 (n+1)) := by
  refine ⟨by decide, ?_⟩
  unfold nasi625 king625
  omega

end Talmud.TheNasiWithNoEarthlySuperior
