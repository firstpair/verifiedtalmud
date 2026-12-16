import VerifiedTalmud.Catalog
/-! 24b:1. The analogy transfers the exclusion of property due later. Track the eligible base alone, leaving the calculation of shares separate. Compare property in possession with a hypothetical base including both current holdings and future receivables. -/
namespace Talmud.PossessionAndTheLevirsInheritance
open Catalog

def words : List String := ["למאי", "הלכתא", "לגריעותא", "מה", "בכור", "אינו", "נוטל", "בראוי", "כבמוחזק", "אף", "האי", "אינו", "נוטל", "בראוי", "כבמוחזק:"]

abbrev base310 (held dueLater : Nat) := held + 0 * dueLater

theorem textualCase (h d x : Nat) :
    ((words.drop 3).take 6 = ["מה", "בכור", "אינו", "נוטל", "בראוי", "כבמוחזק"] ∧
     (words.drop 9).take 6 = ["אף", "האי", "אינו", "נוטל", "בראוי", "כבמוחזק:"]) ∧
    (base310 h (d+x) = base310 h d) := by
  refine ⟨by decide, ?_⟩
  unfold base310
  omega

theorem consequence (h d : Nat) :
    ((words.drop 0).take 3 = ["למאי", "הלכתא", "לגריעותא"]) ∧
    (base310 h d < h + d ↔ 0 < d) := by
  refine ⟨by decide, ?_⟩
  unfold base310
  omega

end Talmud.PossessionAndTheLevirsInheritance
