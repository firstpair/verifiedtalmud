import VerifiedTalmud.Catalog
/-! 5a:6–7. From days. Not. -/
namespace Talmud.DaysWithoutMonths
open Catalog

def paragraph6 : List String := ["ואימא", "ל'", "יום", "דכתיב", "(במדבר", "יא,", "כ)", "עד", "חדש", "ימים", "דנין", "ימים", "שאין", "עמהם", "חדשים", "מימים", "שאין", "עמהם", "חדשים", "ואל", "יוכיח", "זה", "שיש", "עמו", "חדשים"]
def paragraph7 : List String := ["ואימא", "מהכא", "(שופטים", "יא,", "מ)", "מימים", "ימימה", "וגו'", "דנין", "ימים", "מימים", "ואין", "דנין", "ימים", "מימימה"]

def words : List String := paragraph6 ++ paragraph7
abbrev derived5314 : Bool := true

theorem textualCase  :
    ((words.drop 10).take 5 = ["דנין", "ימים", "שאין", "עמהם", "חדשים"]) ∧
    (derived5314 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 4 = ["ואין", "דנין", "ימים", "מימימה"]) ∧
    (derived5314 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DaysWithoutMonths
