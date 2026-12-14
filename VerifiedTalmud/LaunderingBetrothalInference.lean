import VerifiedTalmud.Catalog
/-! 43a:16. The flags record whether betrothal is permitted in the period when laundering is forbidden and in the period when it is permitted. Only permission in the stricter period joined with prohibition in the more lenient one. -/
namespace Talmud.LaunderingBetrothalInference
open Catalog

def words : List String := ["חוץ", "מן", "האלמנה", "וכו':", "אמר", "רב", "חסדא", "ק\"ו", "ומה", "במקום", "שאסור", "לכבס", "מותר", "ליארס", "מקום", "שמותר", "לכבס", "אינו", "דין", "שמותר", "ליארס"]

abbrev inference (strictPermits lenientPermits : Bool) := !strictPermits || lenientPermits

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 6).take 1 = ["חסדא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 8).take 6 = ["ומה", "במקום", "שאסור", "לכבס", "מותר", "ליארס"]) ∧
    (inference true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (s l : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 14).take 7 = ["מקום", "שמותר", "לכבס", "אינו", "דין", "שמותר", "ליארס"]) ∧
    (inference s l = false ↔ s = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

end Talmud.LaunderingBetrothalInference
