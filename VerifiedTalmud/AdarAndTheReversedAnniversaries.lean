import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 31b:7. Ravina questions the order of vesting. In 31b:6 the purchases fall on the fifteenth of Adar I and first of Adar II. Compare the anniversaries in the following single Adar, counting day one as offset zero. Assume the first sale occurs in the intercalated month and the second in the following month. Compare their day numbers when both anniversaries use the same month. -/
namespace Talmud.AdarAndTheReversedAnniversaries
open Catalog

def words : List String := ["מתקיף", "לה", "רבינא", "ולימא", "ליה", "אנא", "קדים", "שחין", "נורא", "מקמא", "דידך", "משום", "דאמר", "ליה", "את", "נחית", "לעיבורא:"]

abbrev earlier2112 (first second day : Nat) := second ≤ day ∧ day < first

def inPassage (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((words.drop 2).take 1 = ["רבינא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «ravina-unspecified» = true ∧
     (words.drop 0).take 11 = ["מתקיף", "לה", "רבינא", "ולימא", "ליה", "אנא", "קדים", "שחין", "נורא", "מקמא", "דידך"] ∧
     (words.drop 14).take 3 = ["את", "נחית", "לעיבורא:"]) ∧
    (earlier2112 15 1 (n+1) ↔ n < 14) := by
  refine ⟨by decide, ?_⟩
  unfold earlier2112
  omega

theorem consequence (a b : Nat) :
    (inPassage «ravina-unspecified» = true ∧
     (words.drop 11).take 6 = ["משום", "דאמר", "ליה", "את", "נחית", "לעיבורא:"]) ∧
    ((∃ d, earlier2112 a b d) ↔ b < a) := by
  refine ⟨by decide, ?_⟩
  unfold earlier2112
  constructor
  · rintro ⟨d, hd⟩
    omega
  · intro h
    exact ⟨b, Nat.le_refl b, h⟩

end Talmud.AdarAndTheReversedAnniversaries
