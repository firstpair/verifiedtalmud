import VerifiedTalmud.Catalog
/-! 35b:6. The first flag marks food prepared in purity, the second that the purity was at the level of sacred food. Such food is treated like teruma. The speaker, Rabbi Elazar son of Rabbi Tzadok, is left unnamed because the catalog cannot yet tell his two entries apart. Like teruma, it renders two degrees impure and disqualifies one more: three degrees in all. -/
namespace Talmud.LikeTerumaTwoAndOne
open Catalog

def words : List String := ["ר\"א", "ברבי", "צדוק", "אומר", "הרי", "הן", "כתרומה", "לטמא", "שנים", "ולפסול", "אחד:"]

abbrev asTeruma (preparedPure sacredLevel : Bool) : Bool := preparedPure && sacredLevel
abbrev degrees (impart disqualify : Nat) : Nat := impart + disqualify

theorem textualCase (s : Bool) :
    ((words.drop 4).take 3 = ["הרי", "הן", "כתרומה"]) ∧
    (asTeruma true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Nat) :
    ((words.drop 7).take 4 = ["לטמא", "שנים", "ולפסול", "אחד:"]) ∧
    (d = 2 → degrees d 1 = 3) := by
  refine ⟨by decide, ?_⟩
  unfold degrees
  omega

end Talmud.LikeTerumaTwoAndOne
