import VerifiedTalmud.Catalog
/-! 82a:2–3. The first flag marks a loan on collateral, the second a loan of produce rather than money. The mishna is read as incomplete and wholly Rabbi Yehuda’s: a lender on collateral is a paid bailee only when he lent produce. -/
namespace Talmud.LoanOnCollateralMoneyOrProduce
open Catalog

def paragraph2 : List String := ["והא", "מדקתני", "סיפא", "ר'", "יהודה", "אומר", "הלוהו", "מעות", "שומר", "חנם", "הלוהו", "פירות", "שומר", "שכר", "מכלל", "דלתנא", "קמא", "לא", "שני", "ליה"]
def paragraph3 : List String := ["כולה", "רבי", "יהודה", "היא", "וחסורי", "מיחסרא", "והכי", "קתני", "הלוהו", "על", "המשכון", "שומר", "שכר", "במה", "דברים", "אמורים", "שהלוהו", "פירות", "אבל", "הלוהו", "מעות", "שומר", "חנם", "שרבי", "יהודה", "אומר", "הלוהו", "מעות", "שומר", "חנם", "הלוהו", "פירות", "שומר", "שכר"]

def words : List String := paragraph2 ++ paragraph3
abbrev paidBailee (collateral produce : Bool) := collateral && produce

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 8 = ["הלוהו", "מעות", "שומר", "חנם", "הלוהו", "פירות", "שומר", "שכר"]) ∧
    (paidBailee true false = false ∧ paidBailee true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 6 = ["כולה", "רבי", "יהודה", "היא", "וחסורי", "מיחסרא"]) ∧
    (paidBailee true p = p ∧ paidBailee false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.LoanOnCollateralMoneyOrProduce
