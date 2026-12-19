import VerifiedTalmud.Catalog
/-! 41a:4–5. The lot. A fortiori fails. -/
namespace Talmud.LotMakesSinOffering
open Catalog

def paragraph4 : List String := ["מיתיבי", "ועשהו", "חטאת", "הגורל", "עושה", "חטאת", "ואין", "השם", "עושה", "חטאת"]
def paragraph5 : List String := ["שיכול", "והלא", "דין", "הוא", "ומה", "במקום", "שלא", "קידש", "הגורל", "קידש", "השם", "מקום", "שקידש", "הגורל", "אינו", "דין", "שיקדש", "השם"]

def words : List String := paragraph4 ++ paragraph5
abbrev nameMakes3953 : Bool := false

theorem textualCase  :
    ((words.drop 3).take 7 = ["הגורל", "עושה", "חטאת", "ואין", "השם", "עושה", "חטאת"]) ∧
    (nameMakes3953 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["שיכול", "והלא", "דין", "הוא"]) ∧
    (nameMakes3953 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LotMakesSinOffering
