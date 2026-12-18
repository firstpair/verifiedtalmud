import VerifiedTalmud.Catalog
/-! 35a:5. The flag says whether it is a utensil. A tent. -/
namespace Talmud.UtensilOrTent
open Catalog

def words : List String := ["מאי", "לאו", "בהא", "קמפלגי", "מר", "סבר", "כלי", "הוא", "ומר", "סבר", "אהל", "הוא"]

abbrev impure3420 (utensil : Bool) : Bool := utensil

theorem textualCase  :
    ((words.drop 4).take 4 = ["מר", "סבר", "כלי", "הוא"]) ∧
    (impure3420 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["ומר", "סבר", "אהל", "הוא"]) ∧
    (impure3420 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UtensilOrTent
