import VerifiedTalmud.Catalog
/-! 82a:1. The flag says whether money was lent. Money here, produce there. -/
namespace Talmud.MoneyOrProduceLoan
open Catalog

def words : List String := ["הלוהו", "על", "המשכון", "קתני", "אלא", "לא", "קשיא", "כאן", "שהלוהו", "מעות", "כאן", "שהלוהו", "פירות"]

abbrev collateralAtLoan3075 (money : Bool) : Bool := money

theorem textualCase  :
    ((words.drop 0).take 4 = ["הלוהו", "על", "המשכון", "קתני"]) ∧
    (collateralAtLoan3075 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["כאן", "שהלוהו", "מעות", "כאן", "שהלוהו", "פירות"]) ∧
    (collateralAtLoan3075 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MoneyOrProduceLoan
