import VerifiedTalmud.Catalog
/-! 37a:15–16. The flag records that the lender holds something of the borrower’s. Abaye tests this reason with a lender living in the borrower’s courtyard. The reply rests on Rabbi Yitzḥak’s teaching that a creditor acquires a pledge. The flag now records that acquisition. -/
namespace Talmud.PledgeHeldBySeizure
open Catalog

def paragraph15 : List String := ["אמר", "רבא", "משום", "דתפס", "ליה", "אמר", "ליה", "אביי", "אלא", "מעתה", "הלוהו", "ודר", "בחצרו", "דתפיס", "ליה", "הכי", "נמי", "דלא", "משמט"]
def paragraph16 : List String := ["אמר", "ליה", "שאני", "משכון", "דקני", "ליה", "מדרבי", "יצחק", "דאמר", "רבי", "יצחק", "מנין", "לבעל", "חוב", "שקונה", "משכון", "שנאמר", "(דברים", "כד,", "יג)", "ולך", "תהיה", "צדקה", "אם", "אינו", "קונה", "צדקה", "מנין", "מכאן", "לבעל", "חוב", "שקונה", "משכון"]

def words : List String := paragraph15 ++ paragraph16
abbrev cancelled (holds : Bool) := !holds

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «abaye» then decide ((words.drop 7).take 1 = ["אביי"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 25).take 2 = ["מדרבי", "יצחק"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 2).take 3 = ["משום", "דתפס", "ליה"]) ∧
    (cancelled h = false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 21).take 4 = ["שאני", "משכון", "דקני", "ליה"] ∧
     (words.drop 31).take 4 = ["לבעל", "חוב", "שקונה", "משכון"]) ∧
    (cancelled a = cancelled b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PledgeHeldBySeizure
