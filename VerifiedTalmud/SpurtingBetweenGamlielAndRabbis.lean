import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 38a:12–13. The flags mark that blood spurted and that spurting is a superior sign of life. The suggestion is that spurting counts only because it is superior. Ranks are ordinal: the Rabbis’ requirement is rank 1 and Rabban Gamliel’s (both foreleg and hind leg) rank 3. The mishna places the sign of the tanna who says “it suffices if it spurted” strictly between them, so it is rank 2. Rabban Gamliel is the Yavneh patriarch of the mishna. -/
namespace Talmud.SpurtingBetweenGamlielAndRabbis
open Catalog

def paragraph12 : List String := ["ודלמא", "שאני", "זינוק", "דעדיף"]
def paragraph13 : List String := ["ומי", "עדיף", "והתנן", "ר\"א", "אומר", "דייה", "אם", "זינקה", "קל", "מדרבן", "גמליאל", "ועדיף", "מדרבנן"]

def words : List String := paragraph12 ++ paragraph13
abbrev spurtSuffices (spurt superior : Bool) : Bool := spurt && superior
abbrev between (lo e hi : Nat) : Prop := lo < e ∧ e < hi

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 12).take 3 = ["קל", "מדרבן", "גמליאל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((paragraph13.drop 3).take 2 = ["ר\"א", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 4 = ["ודלמא", "שאני", "זינוק", "דעדיף"]) ∧
    (spurtSuffices true s = s ∧ spurtSuffices false s = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e : Nat) :
    (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((inPassage «rabban-gamliel» = true ∧
     (words.drop 12).take 5 = ["קל", "מדרבן", "גמליאל", "ועדיף", "מדרבנן"]) ∧
    (between 1 e 3 ↔ e = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold between
  omega

end Talmud.SpurtingBetweenGamlielAndRabbis
