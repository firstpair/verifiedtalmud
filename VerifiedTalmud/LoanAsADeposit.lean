import VerifiedTalmud.Catalog
/-! 47b:4–5. The first flag marks betrothal by a loan and the second that a peruta’s worth remains. The first flag marks treating a loan as a deposit and the second that it is still unspent. Rabbi Meir, abbreviated here, is not linked. -/
namespace Talmud.LoanAsADeposit
open Catalog

def paragraph4 : List String := ["אלא", "תריץ", "הכי", "ובמלוה", "אע\"פ", "שנשתייר", "הימנה", "שוה", "פרוטה", "אינה", "מקודשת"]
def paragraph5 : List String := ["ר'", "שמעון", "בן", "אלעזר", "אומר", "משום", "ר\"מ", "מלוה", "הרי", "היא", "כפקדון", "במאי", "קמיפלגי", "אמר", "רבה", "אשכחתינהו", "לרבנן", "בבי", "רב", "דיתבי", "וקאמרי", "במלוה", "ברשות", "בעלים", "לחזרה", "והוא", "הדין", "לאונסין", "קמיפלגי"]

def words : List String := paragraph4 ++ paragraph5
abbrev betrothed (byLoan perutaRemains : Bool) := !byLoan && perutaRemains
abbrev lenderMayRetract (likeDeposit unspent : Bool) := likeDeposit && unspent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 11).take 5 = ["ר'", "שמעון", "בן", "אלעזר", "אומר"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 24).take 3 = ["אמר", "רבה", "אשכחתינהו"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 3).take 8 = ["ובמלוה", "אע\"פ", "שנשתייר", "הימנה", "שוה", "פרוטה", "אינה", "מקודשת"]) ∧
    (betrothed true p = false ∧ betrothed false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d u : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 18).take 4 = ["מלוה", "הרי", "היא", "כפקדון"]) ∧
    (lenderMayRetract d u = true ↔ (d = true ∧ u = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases u <;> decide

end Talmud.LoanAsADeposit
