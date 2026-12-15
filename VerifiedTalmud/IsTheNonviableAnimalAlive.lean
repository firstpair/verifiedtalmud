import VerifiedTalmud.Catalog
/-! 136a:6. The first flag marks that the animal counts as alive, the second that it was slaughtered. On this view it is alive, so its slaughter takes effect. He holds it counts as dead, so slaughter does not take effect. -/
namespace Talmud.IsTheNonviableAnimalAlive
open Catalog

def words : List String := ["מאי", "לאו", "בהא", "קא", "מיפלגי", "דמר", "סבר", "חי", "הוא", "ומ\"ס", "מת", "הוא"]

abbrev slaughterEffective (consideredAlive performed : Bool) : Bool := consideredAlive && performed

theorem textualCase (p : Bool) :
    ((words.drop 5).take 4 = ["דמר", "סבר", "חי", "הוא"]) ∧
    (slaughterEffective true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 10).take 2 = ["מת", "הוא"]) ∧
    (slaughterEffective false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IsTheNonviableAnimalAlive
