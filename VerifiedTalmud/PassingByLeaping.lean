import VerifiedTalmud.Catalog
/-! 64b:10–11. The first flag marks leaping over the fire, the second walking through on foot. Walking is not the manner of passing. -/
namespace Talmud.PassingByLeaping
open Catalog

def paragraph10 : List String := ["רבא", "אמר", "כמשוורתא", "דפוריא"]
def paragraph11 : List String := ["תניא", "כוותיה", "דרבא", "אינו", "חייב", "עד", "שיעבירנו", "דרך", "עברה", "העבירה", "ברגל", "פטור"]

def words : List String := paragraph10 ++ paragraph11
abbrev liable (leaping onFoot : Bool) := leaping && !onFoot

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (l f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 2 = ["כמשוורתא", "דפוריא"]) ∧
    (liable l f = true ↔ l = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 3 = ["העבירה", "ברגל", "פטור"]) ∧
    (liable l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.PassingByLeaping
