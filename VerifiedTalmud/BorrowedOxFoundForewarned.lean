import VerifiedTalmud.Catalog
/-! 40a:20–21. The owner pays half the damage and the borrower pays half. With damage of one hundred, each pays fifty, so the full damage is paid; the sum is illustrative. The pair gives the owner’s and the borrower’s payments. The owner pays half the damage and the borrower, who returned the ox, pays nothing. -/
namespace Talmud.BorrowedOxFoundForewarned
open Catalog

def paragraph20 : List String := ["ת\"ר", "שאלו", "בחזקת", "תם", "ונמצא", "מועד", "בעלים", "משלמין", "חצי", "נזק", "ושואל", "משלם", "חצי", "נזק"]
def paragraph21 : List String := ["הועד", "בבית", "שואל", "והחזירו", "לבעלים", "בעלים", "משלמין", "חצי", "נזק", "ושואל", "פטור", "מכלום"]

def words : List String := paragraph20 ++ paragraph21
abbrev borrowerPays (borrowedAsInnocuous foundForewarned : Bool) (damage : Nat) : Nat := if borrowedAsInnocuous && foundForewarned then damage / 2 else 0
abbrev afterReturn (damage : Nat) : Nat × Nat := (damage / 2, 0)

theorem textualCase  :
    ((words.drop 10).take 4 = ["ושואל", "משלם", "חצי", "נזק"]) ∧
    (100 / 2 + borrowerPays true true 100 = 100 ∧ borrowerPays false true 100 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 3 = ["ושואל", "פטור", "מכלום"]) ∧
    (afterReturn 100 = (50, 0)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BorrowedOxFoundForewarned
