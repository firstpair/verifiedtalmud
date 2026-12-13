import VerifiedTalmud.Catalog
/-! 21a:10. Under Rava’s stated class size of twenty-five, any division of fifty pupils between two teachers that keeps both within that size yields two equal groups. Rava specifies an assistant for forty. That example exceeds a single full class by fifteen and falls ten below two full classes. No intermediate staffing rule is inferred. -/
namespace Talmud.RavaAndTheClassOfFifty
open Catalog

def words : List String := ["ואמר", "רבא", "סך", "מקרי", "דרדקי", "עשרין", "וחמשה", "ינוקי", "ואי", "איכא", "חמשין", "מותבינן", "תרי", "ואי", "איכא", "ארבעין", "מוקמינן", "ריש", "דוכנא", "ומסייעין", "ליה", "ממתא"]

def fullClass := 25

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 6 = ["סך", "מקרי", "דרדקי", "עשרין", "וחמשה", "ינוקי"] ∧
     (words.drop 8).take 5 = ["ואי", "איכא", "חמשין", "מותבינן", "תרי"]) ∧
    (a+b = 50 → a ≤ fullClass → b ≤ fullClass → a = 25 ∧ b = 25) := by
  refine ⟨by decide, ?_⟩
  unfold fullClass
  omega

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 9 = ["ואי", "איכא", "ארבעין", "מוקמינן", "ריש", "דוכנא", "ומסייעין", "ליה", "ממתא"]) ∧
    (n = 40 → n - fullClass = 15 ∧ 2*fullClass - n = 10) := by
  refine ⟨by decide, ?_⟩
  unfold fullClass
  omega

end Talmud.RavaAndTheClassOfFifty
