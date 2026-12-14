import VerifiedTalmud.Catalog
/-! 37b:8. Restrict to dishes containing flour. The turnip exception requires meat and an ordinary meal. With the dish held fixed, the guests condition changes the assessment exactly for turnip stew with meat. -/
namespace Talmud.NahmanTurnipStew
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "מצטמק", "ויפה", "לו", "אסור", "מצטמק", "ורע", "לו", "מותר", "כללא", "דמלתא", "כל", "דאית", "ביה", "מיחא", "מצטמק", "ורע", "לו", "לבר", "מתבשיל", "דליפתא", "דאף", "על", "גב", "דאית", "ביה", "מיחא", "מצטמק", "ויפה", "לו", "הוא", "והני", "מילי", "דאית", "ביה", "בשרא", "אבל", "לית", "ביה", "בשרא", "מצטמק", "ורע", "לו", "הוא", "וכי", "אית", "ביה", "בשרא", "נמי", "לא", "אמרן", "אלא", "דלא", "קבעי", "לה", "לאורחין", "אבל", "קבעי", "לה", "לאורחין", "מצטמק", "ורע", "לו", "לפדא", "דייסא", "ותמרי", "מצטמק", "ורע", "להן"]

abbrev improves (turnip meat guests : Bool) := turnip && meat && !guests

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 1 = ["נחמן"]) else
  false

theorem textualCase (t m g : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "נחמן"] ∧
     (words.drop 20).take 3 = ["לבר", "מתבשיל", "דליפתא"] ∧
     (words.drop 33).take 5 = ["והני", "מילי", "דאית", "ביה", "בשרא"]) ∧
    (improves t m g = true ↔ t = true ∧ m = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases m <;> cases g <;> decide

theorem consequence (t m : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 58).take 7 = ["אבל", "קבעי", "לה", "לאורחין", "מצטמק", "ורע", "לו"]) ∧
    (improves t m false ≠ improves t m true ↔ t = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases m <;> decide

end Talmud.NahmanTurnipStew
