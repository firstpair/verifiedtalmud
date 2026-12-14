import VerifiedTalmud.Catalog
/-! 16a:11–13. The number selects the explanation (0 Rav Nahman bar Yitzhak, 1 Rav Pappa); the first flag marks a halakha from the Torah, the second one that uproots the verse. On the first explanation he counts only Torah halakha, and shaving the whole body is rabbinic. The coding is as above. Rav Pappa: he counts only halakha that supersedes and uproots, and this one supersedes and adds. Rav Ashi says the baraita that limits the shaving is Rabbi Yishmael’s own. -/
namespace Talmud.HalakhaThatSupersedesTheVerse
open Catalog

def paragraph11 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "כי", "קא", "חשיב", "הלכה", "עוקבת", "מקרא", "הא", "עוקבת", "מדרבנן", "היא"]
def paragraph12 : List String := ["רב", "פפא", "אמר", "כי", "קא", "חשיב", "הלכה", "עוקבת", "ועוקרת", "הא", "עוקבת", "ומוספת", "היא"]
def paragraph13 : List String := ["רב", "אשי", "אמר", "הא", "מתניתא", "מני", "רבי", "ישמעאל", "היא", "דדריש", "כללי", "ופרטי"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev counted (view : Nat) (fromTorah uproots : Bool) : Bool := if view = 0 then fromTorah else if view = 1 then uproots else true

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 2).take 4 = ["נחמן", "בר", "יצחק", "כי"]) else
  if p = «rav-pappa» then decide ((words.drop 16).take 3 = ["פפא", "אמר", "כי"]) else
  if p = «rav-ashi» then decide ((words.drop 29).take 3 = ["אשי", "אמר", "הא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 35).take 3 = ["ישמעאל", "היא", "דדריש"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 11).take 4 = ["הא", "עוקבת", "מדרבנן", "היא"]) ∧
    (counted 0 false u = false ∧ counted 0 true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 24).take 4 = ["הא", "עוקבת", "ומוספת", "היא"]) ∧
    (counted 1 f false = false ∧ counted 1 f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HalakhaThatSupersedesTheVerse
