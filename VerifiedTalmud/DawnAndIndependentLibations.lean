import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 14b:8. Use a discrete clock for the single night in question. Keep Rav Adda bar Ahava unnumbered. Only the dawn disqualification of the independent libations is considered. Other requirements are held fixed. -/
namespace Talmud.DawnAndIndependentLibations
open Catalog

def words : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "ועלות", "השחר", "פוסלת", "בהן", "כאברין"]

abbrev expired (dawn time : Nat) := dawn ≤ time


def participant (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((words.drop 1).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  false

theorem textualCase (d t : Nat) :
    (participant «rav-adda-bar-ahava-unspecified» = true) ∧
    (((words.drop 5).take 5 = ["ועלות", "השחר", "פוסלת", "בהן", "כאברין"]) ∧
    (expired d d ∧ (t < d → ¬ expired d t))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold expired; omega

theorem consequence (d t k : Nat) :
    (participant «rav-adda-bar-ahava-unspecified» = true) ∧
    (((words.drop 5).take 4 = ["ועלות", "השחר", "פוסלת", "בהן"]) ∧
    ((¬ expired d t ∧ expired d (t+k)) ↔ t < d ∧ d-t ≤ k)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold expired; omega

end Talmud.DawnAndIndependentLibations
