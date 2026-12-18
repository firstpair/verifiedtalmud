import VerifiedTalmud.Catalog
/-! 65b:4. The flag says whether the marriage contract is raised. His wife’s marriage contract. -/
namespace Talmud.OpeningWithHerMarriageContract
open Catalog

def words : List String := ["מתני׳", "פותחין", "לאדם", "בכתובת", "אשתו"]

abbrev opening3101 (ketuba : Bool) : Bool := ketuba

theorem textualCase  :
    ((words.drop 0).take 3 = ["מתני׳", "פותחין", "לאדם"]) ∧
    (opening3101 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["בכתובת", "אשתו"]) ∧
    (opening3101 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OpeningWithHerMarriageContract
