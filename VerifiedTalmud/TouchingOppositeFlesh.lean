import VerifiedTalmud.Catalog
/-! 118a:1. Asked. Impure. -/
namespace Talmud.TouchingOppositeFlesh
open Catalog

def words : List String := ["יכול", "הנוגע", "כנגד", "בשר", "מאחוריו", "לא", "יהא", "טמא", "תלמוד", "לומר", "(ויקרא", "יא,", "כד)", "יטמא"]

abbrev impure5465 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 8 = ["יכול", "הנוגע", "כנגד", "בשר", "מאחוריו", "לא", "יהא", "טמא"]) ∧
    (impure5465 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 6 = ["תלמוד", "לומר", "(ויקרא", "יא,", "כד)", "יטמא"]) ∧
    (impure5465 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TouchingOppositeFlesh
