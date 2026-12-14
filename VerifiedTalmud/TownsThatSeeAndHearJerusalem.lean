import VerifiedTalmud.Catalog
/-! 30a:14–15. The flags mark a town that sees Jerusalem, hears it, lies within the Shabbat limit and can come; a town in a valley cannot see. A mountaintop town sees but cannot hear, one beyond the limit is not near, and one cut off by a river cannot come. -/
namespace Talmud.TownsThatSeeAndHearJerusalem
open Catalog

def paragraph14 : List String := ["ועוד", "זאת", "היתה", "ירושלים", "יתירה", "על", "יבנה", "וכו':", "רואה", "פרט", "ליושבת", "בנחל"]
def paragraph15 : List String := ["שומעת", "פרט", "ליושבת", "בראש", "ההר", "קרובה", "פרט", "ליושבת", "חוץ", "לתחום", "ויכולה", "לבוא", "פרט", "למפסיק", "לה", "נהרא:"]

def words : List String := paragraph14 ++ paragraph15
abbrev blowsWithJerusalem (sees hears near canCome : Bool) := sees && hears && near && canCome

theorem textualCase (h n c : Bool) :
    ((words.drop 8).take 4 = ["רואה", "פרט", "ליושבת", "בנחל"]) ∧
    (blowsWithJerusalem false h n c = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases n <;> cases c <;> decide

theorem consequence  :
    ((words.drop 12).take 5 = ["שומעת", "פרט", "ליושבת", "בראש", "ההר"] ∧
     (words.drop 22).take 4 = ["ויכולה", "לבוא", "פרט", "למפסיק"]) ∧
    (blowsWithJerusalem true false true true = false ∧ blowsWithJerusalem true true false true = false ∧ blowsWithJerusalem true true true false = false ∧ blowsWithJerusalem true true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TownsThatSeeAndHearJerusalem
