import VerifiedTalmud.Catalog
/-! 140a:24. The ruling continues on 140b. With an ordinary set-aside reed, one may take the shirt off the reed but may not move the reed out of the shirt. Rava adds on 140b that the implement may itself be moved in this case because it is a utensil. -/
namespace Talmud.TheLinenShirtAndItsSupport
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "האי", "כיתניתא"]

abbrev movable196 (moveSupport utensil : Bool) := !moveSupport || utensil

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "חסדא", "האי", "כיתניתא"]) ∧
    (movable196 m false = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "חסדא", "האי", "כיתניתא"]) ∧
    (movable196 true u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.TheLinenShirtAndItsSupport
