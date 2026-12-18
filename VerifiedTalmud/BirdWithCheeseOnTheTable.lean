import VerifiedTalmud.Catalog
/-! 113a:16–17. The flag says whether he eats them. He will not come to violate one. -/
namespace Talmud.BirdWithCheeseOnTheTable
open Catalog

def paragraph16 : List String := ["מתני׳", "המעלה", "את", "העוף", "עם", "הגבינה", "על", "השלחן", "אינו", "עובר", "בלא", "תעשה:"]
def paragraph17 : List String := ["גמ׳", "הא", "אוכלו", "עובר", "בלא", "תעשה", "שמע", "מינה", "בשר", "עוף", "בחלב", "דאורייתא", "אימא", "המעלה", "את", "העוף", "עם", "הגבינה", "על", "השולחן", "אינו", "בא", "לידי", "לא", "תעשה:"]

def words : List String := paragraph16 ++ paragraph17
abbrev violation2310 (eats : Bool) := eats

theorem textualCase  :
    ((words.drop 8).take 4 = ["אינו", "עובר", "בלא", "תעשה:"]) ∧
    (violation2310 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 5 = ["אינו", "בא", "לידי", "לא", "תעשה:"]) ∧
    (violation2310 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirdWithCheeseOnTheTable
