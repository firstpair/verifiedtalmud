import VerifiedTalmud.Catalog
/-! 79a:13. Take the visible similarities requested by Rabbi Abba as identifying the maternal species. The inference at the end leaves paternal species out of the comparison. Compare the inferred rule with a stricter hypothetical rule. Species are represented by identifiers. -/
namespace Talmud.RabbiAbbasMatchingMules
open Catalog

def words : List String := ["אמר", "ליה", "ר'", "אבא", "לשמעיה", "אי", "מעיילת", "לי", "כודנייתא", "בריספק", "עיין", "להנך", "דדמיין", "להדדי", "ועייל", "לי", "אלמא", "קסבר", "אין", "חוששין", "לזרע", "האב"]

abbrev pair164 (m n _p _q : Nat) := m = n
abbrev strict164 (m n p q : Nat) := m = n ∧ p = q

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 3).take 1 = ["אבא"]) else
  false

theorem textualCase (m n p q r s : Nat) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 10).take 6 = ["עיין", "להנך", "דדמיין", "להדדי", "ועייל", "לי"] ∧
     (words.drop 18).take 4 = ["אין", "חוששין", "לזרע", "האב"]) ∧
    (pair164 m n p q ↔ pair164 m n r s) := by
  refine ⟨by decide, ?_⟩
  unfold pair164
  omega

theorem consequence (m n p q : Nat) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 16).take 6 = ["אלמא", "קסבר", "אין", "חוששין", "לזרע", "האב"]) ∧
    ((pair164 m n p q ∧ ¬ strict164 m n p q) ↔ m = n ∧ p ≠ q) := by
  refine ⟨by decide, ?_⟩
  unfold pair164 strict164
  omega

end Talmud.RabbiAbbasMatchingMules
