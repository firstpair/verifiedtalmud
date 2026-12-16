import VerifiedTalmud.Catalog
/-! 8b:1. The rule on 8a calls for two readings of the original and one of the translation. Identical place names still contribute three recitations. Count recitations for completion with the congregation. The promised length of days is not quantified. -/
namespace Talmud.AtarotAndDivonStillCount
open Catalog

def words : List String := ["ואפילו", "(במדבר", "לב)", "עטרות", "ודיבון", "שכל", "המשלים", "פרשיותיו", "עם", "הצבור", "מאריכין", "לו", "ימיו", "ושנותיו"]

abbrev readings560 (ordinary namesOnly : Nat) := 2*(ordinary+namesOnly) + (ordinary+namesOnly)

theorem textualCase (n k : Nat) :
    ((words.drop 0).take 5 = ["ואפילו", "(במדבר", "לב)", "עטרות", "ודיבון"]) ∧
    (readings560 n (k+1) = readings560 n k + 3) := by
  refine ⟨by decide, ?_⟩
  unfold readings560
  omega

theorem consequence (n k : Nat) :
    ((words.drop 5).take 9 = ["שכל", "המשלים", "פרשיותיו", "עם", "הצבור", "מאריכין", "לו", "ימיו", "ושנותיו"]) ∧
    (readings560 n k - (2*(n+k)+n) = k) := by
  refine ⟨by decide, ?_⟩
  unfold readings560
  omega

end Talmud.AtarotAndDivonStillCount
