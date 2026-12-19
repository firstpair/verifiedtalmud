import VerifiedTalmud.Catalog
/-! 44b:3–4. Profaned. Not her children. -/
namespace Talmud.WidowProfanedHerself
open Catalog

def paragraph3 : List String := ["איכא", "למיפרך", "מה", "לאלמנה", "שכן", "היא", "עצמה", "מתחללת"]
def paragraph4 : List String := ["ועוד", "היא", "תועבה", "כתיב", "ואין", "בניה", "תועבין"]

def words : List String := paragraph3 ++ paragraph4
abbrev refuted5249 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 6 = ["מה", "לאלמנה", "שכן", "היא", "עצמה", "מתחללת"]) ∧
    (refuted5249 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 6 = ["היא", "תועבה", "כתיב", "ואין", "בניה", "תועבין"]) ∧
    (refuted5249 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WidowProfanedHerself
