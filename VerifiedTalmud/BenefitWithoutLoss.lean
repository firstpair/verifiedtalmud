import VerifiedTalmud.Catalog
/-! 20b:3. Each case is described by whether one party benefits and whether the other loses. Rava observes that the cited case and the question differ in the second component. The answer was accepted although the cases are unlike. -/
namespace Talmud.BenefitWithoutLoss
open Catalog

def words : List String := ["אמר", "רבא", "כמה", "לא", "חלי", "ולא", "מרגיש", "גברא", "דמריה", "סייעיה", "דאע\"ג", "דלא", "דמי", "למתניתין", "קבלה", "מיניה", "האי", "זה", "נהנה", "וזה", "חסר", "והאי", "זה", "נהנה", "וזה", "לא", "חסר", "הוא"]

abbrev profile (benefit loss : Bool) := (benefit, loss)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 12 = ["האי", "זה", "נהנה", "וזה", "חסר", "והאי", "זה", "נהנה", "וזה", "לא", "חסר", "הוא"]) ∧
    (profile true a = profile true b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 14).take 2 = ["קבלה", "מיניה"]) ∧
    (profile true true ≠ profile true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BenefitWithoutLoss
