import VerifiedTalmud.Catalog
/-! 50a:3. Count half-measures in the case of the missed morning incense. The quoted restriction concerns inaugurating the golden altar with incense. Leave the subsequent question open. -/
namespace Talmud.TheFullAfternoonIncenseMeasure
open Catalog

def words : List String := ["לא", "הקריבו", "כבש", "בבוקר", "וכו'", "אמר", "ר\"ש", "וכולה", "היתה", "קריבה", "בין", "הערבים", "שאין", "מחנכין", "את", "מזבח", "הזהב", "אלא", "בקטרת", "הסמים:", "חינוך", "מאן", "דכר", "שמיה"]

abbrev afternoon (shimon : Bool) : Nat := if shimon then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 6).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 7 = ["אמר", "ר\"ש", "וכולה", "היתה", "קריבה", "בין", "הערבים"]) ∧
    (afternoon true = 2 * afternoon false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 12 = ["שאין", "מחנכין", "את", "מזבח", "הזהב", "אלא", "בקטרת", "הסמים:", "חינוך", "מאן", "דכר", "שמיה"]) ∧
    ((words.drop 15).take 5 = ["מזבח","הזהב","אלא","בקטרת","הסמים:"] ∧ words.drop 20 = ["חינוך","מאן","דכר","שמיה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFullAfternoonIncenseMeasure
