import VerifiedTalmud.Catalog
/-! 56b:14. Count priests, prophets, officers and kings once each. Split what the city needs into what it has and what it must bring in. -/
namespace Talmud.CityContainingAll
open Catalog

def words : List String := ["תניא", "היה", "רבי", "מאיר", "אומר", "הוא", "עשך", "ויכוננך", "כרכא", "דכולה", "ביה", "ממנו", "כהניו", "ממנו", "נביאיו", "ממנו", "שריו", "ממנו", "מלכיו", "שנאמר", "(זכריה", "י,", "ד)", "ממנו", "פנה", "ממנו", "יתד", "וגו'"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 1 = ["מאיר"]) else
  false

theorem textualCase (p n s m : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 8 = ["ממנו", "כהניו", "ממנו", "נביאיו", "ממנו", "שריו", "ממנו", "מלכיו"]) ∧
    (p = 1 → n = 1 → s = 1 → m = 1 → p + n + s + m = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t i o : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 8).take 3 = ["כרכא", "דכולה", "ביה"]) ∧
    (t = i + o → o = 0 → i = t) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CityContainingAll
