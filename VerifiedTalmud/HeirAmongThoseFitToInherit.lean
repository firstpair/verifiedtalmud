import VerifiedTalmud.Catalog
/-! 130a:7. The first flag marks a designee who is among those fit to inherit, the second a daughter named where there is a son. Then his words are void. His words stand when he names one fit to inherit him, such as a daughter among daughters or a son among sons; a stranger cannot be designated heir. -/
namespace Talmud.HeirAmongThoseFitToInherit
open Catalog

def words : List String := ["איבעית", "אימא", "כוליה", "דרבי", "יוחנן", "בן", "ברוקה", "היא", "וחסורי", "מחסרא", "והכי", "קתני", "האומר", "איש", "פלוני", "יירשני", "במקום", "שיש", "בת", "בתי", "תירשני", "במקום", "שיש", "בן", "לא", "אמר", "כלום", "הא", "בת", "בין", "הבנות", "ובן", "בין", "הבנים", "אם", "אמר", "יירש", "כל", "נכסיו", "דבריו", "קיימין", "שר'", "יוחנן", "אומר", "אם", "אמר", "על", "מי", "שראוי", "ליורשו", "דבריו", "קיימין"]

abbrev standing (fitHeir daughterBesideSon : Bool) := fitHeir && !daughterBesideSon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 3).take 5 = ["דרבי", "יוחנן", "בן", "ברוקה", "היא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 21).take 6 = ["במקום", "שיש", "בן", "לא", "אמר", "כלום"]) ∧
    (standing f true = false ∧ standing true false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 44).take 8 = ["אם", "אמר", "על", "מי", "שראוי", "ליורשו", "דבריו", "קיימין"]) ∧
    (standing true false = true ∧ standing false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.HeirAmongThoseFitToInherit
