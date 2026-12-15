import VerifiedTalmud.Catalog
/-! 62a:15. The first flag marks a creditor eating the produce of a mortgaged field, the second that he deducts it from the debt. Without a deduction the arrangement is interest. The first flag marks a mortgage, the second that it runs without deduction. Ravina says their courts recover it from one lender for another. -/
namespace Talmud.MortgageWithoutDeduction
open Catalog

def words : List String := ["א\"ל", "רבינא", "לרב", "אשי", "והרי", "משכנתא", "בלא", "נכייתא", "דבדיניהם", "מוציאין", "מלוה", "למלוה"]

abbrev usuriousMortgage (eatsProduce deducts : Bool) : Bool := eatsProduce && !deducts
abbrev theirCourtsExtract (mortgage withoutDeduction : Bool) : Bool := mortgage && withoutDeduction

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 3).take 1 = ["אשי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 4).take 4 = ["והרי", "משכנתא", "בלא", "נכייתא"]) ∧
    (usuriousMortgage true false = true ∧ usuriousMortgage p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (m : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 8).take 4 = ["דבדיניהם", "מוציאין", "מלוה", "למלוה"]) ∧
    (theirCourtsExtract true true = true ∧ theirCourtsExtract m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MortgageWithoutDeduction
