import VerifiedTalmud.Catalog
/-! 14b:8. Use a discrete clock for the single night in question. Keep Rav Adda bar Ahava unnumbered. Only the dawn disqualification of the independent libations is considered. Other requirements are held fixed. -/
namespace Talmud.DawnAndIndependentLibations
open Catalog

def words : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "ועלות", "השחר", "פוסלת", "בהן", "כאברין"]

abbrev expired (dawn time : Nat) := dawn ≤ time

theorem textualCase (d t : Nat) :
    ((words.drop 5).take 5 = ["ועלות", "השחר", "פוסלת", "בהן", "כאברין"]) ∧
    (expired d d ∧ (t < d → ¬ expired d t)) := by
  refine ⟨by decide, ?_⟩
  unfold expired; omega

theorem consequence (d t k : Nat) :
    ((words.drop 5).take 4 = ["ועלות", "השחר", "פוסלת", "בהן"]) ∧
    ((¬ expired d t ∧ expired d (t+k)) ↔ t < d ∧ d-t ≤ k) := by
  refine ⟨by decide, ?_⟩
  unfold expired; omega

end Talmud.DawnAndIndependentLibations
