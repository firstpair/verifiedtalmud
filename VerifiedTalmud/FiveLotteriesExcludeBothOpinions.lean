import VerifiedTalmud.Catalog
/-! 26b:1. Use three shared lotteries from Yoma 26a and one per additional assignment. The numbered identity of Eliezer ben Yaakov is left open. Yehuda omits the coal pan lottery and Eliezer ben Yaakov omits the limbs lottery. Either omission gives four. -/
namespace Talmud.FiveLotteriesExcludeBothOpinions
open Catalog

def words : List String := ["ההוא", "דלא", "כרבי", "אליעזר", "בן", "יעקב", "ודלא", "כר'", "יהודה"]

abbrev lotteries (pan limbs : Bool) : Nat := 3 + (if pan then 1 else 0) + (if limbs then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["כר'", "יהודה"]) else
  false

theorem textualCase (p l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 9 = ["ההוא", "דלא", "כרבי", "אליעזר", "בן", "יעקב", "ודלא", "כר'", "יהודה"]) ∧
    (lotteries p l = 5 ↔ p = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 3 = ["ודלא", "כר'", "יהודה"]) ∧
    (lotteries false true = 4 ∧ lotteries true false = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveLotteriesExcludeBothOpinions
