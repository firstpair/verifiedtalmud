import VerifiedTalmud.Catalog
/-! 119a:15. The quotation continues on 119b. For the designated verses some communities double and some recite once. The last two coordinates represent opening and closing blessings. Abaye limits dependence on custom to the closing blessing. The blessing before recitation is common to both practices. -/
namespace Talmud.CustomAndTheClosingBlessingOfHallel
open Catalog

def words : List String := ["תנן", "התם", "מקום", "שנהגו"]

abbrev hallel796 (double closing : Bool) := (if double then 2 else 1, true, closing)

theorem textualCase (c : Bool) :
    ((words.drop 0).take 4 = ["תנן", "התם", "מקום", "שנהגו"]) ∧
    ((hallel796 true c).1 = (hallel796 false c).1 + 1) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d c : Bool) :
    ((words.drop 2).take 2 = ["מקום", "שנהגו"]) ∧
    ((hallel796 d c).2.1 = true ∧ (hallel796 d c).2.2 = c) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

end Talmud.CustomAndTheClosingBlessingOfHallel
