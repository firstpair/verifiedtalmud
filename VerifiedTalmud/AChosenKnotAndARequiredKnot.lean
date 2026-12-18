import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 39a:1. The reply to Rava’s inference from the sons of Rabbi Hiyya at 38b:14 permits voluntary knots. Assume a compliant case in which knots keep the remainder from unraveling. Keep the same simplified physical assumption and compliance condition. Both rules permit tying, but only the optional reading allows an untied case. -/
namespace Talmud.AChosenKnotAndARequiredKnot
open Catalog

def words : List String := ["דלמא", "דאיקטר"]

abbrev compatible1682 (required tied survives : Bool) := (!required || tied) && (tied == survives)
def inPassage (p : Person) : Bool := [«rava»,«sons-of-hiyya-menachot»].contains p

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «sons-of-hiyya-menachot» = true ∧
     (words.drop 0).take 2 = ["דלמא", "דאיקטר"]) ∧
    (compatible1682 true true true = true ∧ compatible1682 false true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «sons-of-hiyya-menachot» = true ∧
     (words.drop 0).take 2 = ["דלמא", "דאיקטר"]) ∧
    (compatible1682 true t s ≠ compatible1682 false t s ↔ t = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

end Talmud.AChosenKnotAndARequiredKnot
