import VerifiedTalmud.Catalog
/-! 29a:9–11. The flags mark that another route existed, Rabbi Meir’s view that stumbling is negligence, and that the owner stumbled. With another route he is negligent on all views; without one he is forced. The same flags. They differ where the owner stumbled and the camel fell over him: liable on Rabbi Meir’s view, exempt on the Rabbis’ (the disputants are named earlier on the page). -/
namespace Talmud.CamelThatStumbledOnItsOwner
open Catalog

def paragraph9 : List String := ["אמר", "רב", "אחא", "כגון", "דעברה", "במיא", "דרך", "שרעתא", "דנהרא"]
def paragraph10 : List String := ["ה\"ד", "אי", "דאיכא", "דרכא", "אחרינא", "פושע", "הוא", "ואי", "דליכא", "דרכא", "אחרינא", "אנוס", "הוא"]
def paragraph11 : List String := ["אלא", "משכחת", "לה", "דאתקיל", "ואתקילה", "ביה", "גמלא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev liable (otherRoute meirView stumbled : Bool) : Bool := otherRoute || (stumbled && meirView)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 0).take 4 = ["אמר", "רב", "אחא", "כגון"]) else
  false

theorem textualCase (m s : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 10).take 6 = ["אי", "דאיכא", "דרכא", "אחרינא", "פושע", "הוא"]) ∧
    (liable true m s = true ∧ liable false m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 25).take 4 = ["דאתקיל", "ואתקילה", "ביה", "גמלא"]) ∧
    (liable false true s = s ∧ liable false false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CamelThatStumbledOnItsOwner
