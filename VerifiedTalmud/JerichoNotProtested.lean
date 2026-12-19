import VerifiedTalmud.Catalog
/-! 71a:17. These. Grafting palms. -/
namespace Talmud.JerichoNotProtested
open Catalog

def words : List String := ["ואלו", "שלא", "מיחו", "בידם", "מרכיבין", "דקלים", "כל", "היום", "וכורכין", "את", "שמע", "וקוצרין", "וגודשין", "לפני", "העומר", "ואלו", "שמיחו", "בידם"]

abbrev protested5170 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["ואלו", "שלא", "מיחו", "בידם"]) ∧
    (protested5170 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["מרכיבין", "דקלים", "כל", "היום"]) ∧
    (protested5170 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JerichoNotProtested
