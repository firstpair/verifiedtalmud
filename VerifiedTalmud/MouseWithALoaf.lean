import VerifiedTalmud.Catalog
/-! 10b:4–5. The flags mark crumbs found after a mouse carried a loaf in, a loaf seen leaving, and the same animal leaving. A mouse does not crumble its food, so the crumbs are not the loaf and the rest must be sought. If the mouse that left is the one that entered, the loaf left the house and no search is needed; otherwise one must search. The question stays open; the model records the first branch. -/
namespace Talmud.MouseWithALoaf
open Catalog

def paragraph4 : List String := ["אמר", "רבא", "עכבר", "נכנס", "וככר", "בפיו", "ונכנס", "אחריו", "ומצא", "פירורין", "צריך", "בדיקה", "מפני", "שאין", "דרכו", "של", "עכבר", "לפרר", "ואמר", "רבא", "תינוק", "נכנס", "וככר", "בידו", "ונכנס", "אחריו", "ומצא", "פירורין", "א\"צ", "בדיקה", "מפני", "שדרכו", "של", "תינוק", "לפרר"]
def paragraph5 : List String := ["בעי", "רבא", "עכבר", "נכנס", "וככר", "בפיו", "ועכבר", "יוצא", "וככר", "בפיו", "מהו", "מי", "אמרינן", "היינו", "האי", "דעל", "והיינו", "האי", "דנפק", "או", "דילמא", "אחרינא", "הוא"]

def words : List String := paragraph4 ++ paragraph5
abbrev mustSearch (crumbsFromMouse loafLeft sameAnimal : Bool) := crumbsFromMouse || !(loafLeft && sameAnimal)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (l s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 6 = ["מפני", "שאין", "דרכו", "של", "עכבר", "לפרר"]) ∧
    (mustSearch true l s = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 35).take 10 = ["בעי", "רבא", "עכבר", "נכנס", "וככר", "בפיו", "ועכבר", "יוצא", "וככר", "בפיו"]) ∧
    (mustSearch false true true = false ∧ mustSearch false false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MouseWithALoaf
