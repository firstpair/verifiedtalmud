import VerifiedTalmud.Catalog
/-! 57b:19. The restrictive interpretation includes first fruits and the two loaves in the first produce category. This is the narrower reading discussed here. Other offerings such as the meat of a sin offering satisfy neither condition. -/
namespace Talmud.TheRampAndFirstProduce
open Catalog

def words : List String := ["הוא", "דרבי", "לך", "כבש", "כמזבח", "אבל", "מידי", "אחרינא", "לא"]

abbrev included208 (firstFruit twoLoaves : Bool) := firstFruit || twoLoaves

theorem textualCase  :
    ((words.drop 0).take 5 = ["הוא", "דרבי", "לך", "כבש", "כמזבח"]) ∧
    (included208 true false = true ∧ included208 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f l : Bool) :
    ((words.drop 5).take 4 = ["אבל", "מידי", "אחרינא", "לא"]) ∧
    (included208 f l = false ↔ f = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

end Talmud.TheRampAndFirstProduce
