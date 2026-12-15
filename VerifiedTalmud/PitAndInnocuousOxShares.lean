import VerifiedTalmud.Catalog
/-! 53a:13–14. The variable d is the damage, taken as a multiple of four. If each caused all of it, Rabbi Natan should have ruled half and half, and the two halves cover the whole loss. The variable d is the damage, a multiple of four. The pit owner pays half, the owner of the innocuous ox a quarter (half of his half), and the injured party loses the remaining quarter. -/
namespace Talmud.PitAndInnocuousOxShares
open Catalog

def paragraph13 : List String := ["ובתם", "מאי", "קסבר", "אי", "קסבר", "האי", "כוליה", "הזיקא", "עבד", "והאי", "כוליה", "הזיקא", "עבד", "האי", "משלם", "פלגא", "והאי", "משלם", "פלגא"]
def paragraph14 : List String := ["ואי", "קסבר", "האי", "פלגא", "הזיקא", "עבד", "והאי", "פלגא", "הזיקא", "עבד", "בעל", "הבור", "משלם", "פלגא", "ובעל", "השור", "רביע", "ואידך", "ריבעא", "מפסיד"]

def words : List String := paragraph13 ++ paragraph14
abbrev fullShare (d : Nat) : Nat := d / 2
abbrev halfShares (d : Nat) : Nat := d / 2 + d / 4

theorem textualCase (d k : Nat) :
    ((words.drop 13).take 6 = ["האי", "משלם", "פלגא", "והאי", "משלם", "פלגא"]) ∧
    (d = 4 * k → fullShare d + fullShare d = d) := by
  refine ⟨by decide, ?_⟩
  unfold fullShare
  omega

theorem consequence (d k : Nat) :
    ((words.drop 29).take 10 = ["בעל", "הבור", "משלם", "פלגא", "ובעל", "השור", "רביע", "ואידך", "ריבעא", "מפסיד"]) ∧
    (d = 4 * k → halfShares d + k = d) := by
  refine ⟨by decide, ?_⟩
  unfold halfShares
  omega

end Talmud.PitAndInnocuousOxShares
