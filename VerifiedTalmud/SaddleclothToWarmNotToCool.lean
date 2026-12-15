import VerifiedTalmud.Catalog
/-! 53a:10–11. The first flag says placing it relieves the animal’s suffering, the second that it is Shabbat. On Shabbat it is permitted only for the animal’s relief. Rav Pappa: placing it to warm the donkey relieves suffering, for a donkey is cold even in summer; removing it to cool the donkey does not. -/
namespace Talmud.SaddleclothToWarmNotToCool
open Catalog

def paragraph10 : List String := ["דכולי", "עלמא", "מיהת", "מרדעת", "מותר", "מאי", "שנא", "מאוכף", "שאני", "התם", "דאפשר", "דנפיל", "ממילא"]
def paragraph11 : List String := ["רב", "פפא", "אמר", "כאן", "לחממה", "כאן", "לצננה", "לחממה", "אית", "לה", "צערא", "לצננה", "לית", "לה", "צערא", "והיינו", "דאמרי", "אינשי", "חמרא", "אפי'", "בתקופת", "תמוז", "קרירא", "לה"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayPlace (relievesPain onShabbat : Bool) : Bool := relievesPain || !onShabbat
abbrev pain (toWarm : Bool) : Bool := toWarm

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 13).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 5 = ["דכולי", "עלמא", "מיהת", "מרדעת", "מותר"]) ∧
    (mayPlace r true = r ∧ mayPlace r false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 16).take 4 = ["כאן", "לחממה", "כאן", "לצננה"]) ∧
    (mayPlace (pain true) true = true ∧ mayPlace (pain false) true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SaddleclothToWarmNotToCool
