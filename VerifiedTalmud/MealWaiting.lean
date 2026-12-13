import VerifiedTalmud.Catalog
/-! 59b:12. DISTINCTION Abaye’s cited rule concerns waiting over one dish. The privilege of reaching first can be delegated. -/
namespace Talmud.MealWaiting
open Catalog

inductive Guests where | pair | trio deriving DecidableEq
def order (p : Person) (g : Guests) (honor : Bool) :=
  if p = «abaye» then (g == .pair, !honor) else (false,false)

theorem separate (g : Guests) (h : Bool) :
    (order «abaye» g h).1 = (order «abaye» g (!h)).1 ∧
    (order «abaye» g h).2 ≠ (order «abaye» g (!h)).2 := by cases g <;> cases h <;> decide

theorem infer (a b : Guests) (c d : Bool) :
    order «abaye» a c = order «abaye» b d ↔ a = b ∧ c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Talmud.MealWaiting
