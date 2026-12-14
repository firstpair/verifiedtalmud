import VerifiedTalmud.Catalog
/-! 51a:4–5. The objection notes that she would be stoned for it. Rank the penalties by severity. Rava ascribes the baraita to the view that burning is graver than stoning. The author is abbreviated and is not linked. -/
namespace Talmud.BurningForThePriestsDaughter
open Catalog

def paragraph4 : List String := ["אמר", "מר", "יכול", "אפילו", "חיללה", "שבת", "חיללה", "שבת", "בת", "סקילה", "היא"]
def paragraph5 : List String := ["אמר", "רבא", "הא", "מני", "ר\"ש", "היא", "דאמר", "שריפה", "חמורה", "סד\"א", "הואיל", "ואחמיר", "בהו", "רחמנא", "בכהני", "דרבי", "בהו", "מצות", "יתירות", "תידון", "בשריפה", "קא", "משמע", "לן"]

def words : List String := paragraph4 ++ paragraph5
abbrev stoned (desecratedSabbath : Bool) := desecratedSabbath

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 11).take 4 = ["אמר", "רבא", "הא", "מני"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 5 = ["חיללה", "שבת", "בת", "סקילה", "היא"]) ∧
    (stoned d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (stoning burning : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 18).take 2 = ["שריפה", "חמורה"]) ∧
    (stoning < burning → max stoning burning = burning) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BurningForThePriestsDaughter
