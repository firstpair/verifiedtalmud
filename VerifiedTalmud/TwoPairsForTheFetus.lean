import VerifiedTalmud.Catalog
/-! 75b:5. Rav Ḥisda reads the four signs as two alternative pairs. Each flag stands for an independently effective pair. In the case under discussion the fetus’s own pair provides the alternative. -/
namespace Talmud.TwoPairsForTheFetus
open Catalog

def words : List String := ["א\"ל", "לדידי", "נמי", "לא", "קשיא", "ד'", "סימנים", "אכשר", "ביה", "רחמנא"]

abbrev permitted587 (mother own : Bool) := mother || own

theorem textualCase (f : Bool) :
    ((words.drop 5).take 5 = ["ד'", "סימנים", "אכשר", "ביה", "רחמנא"]) ∧
    (permitted587 true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 5).take 5 = ["ד'", "סימנים", "אכשר", "ביה", "רחמנא"]) ∧
    (permitted587 false f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TwoPairsForTheFetus
