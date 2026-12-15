import VerifiedTalmud.Catalog
/-! 38b:3. The flags mark that the food is a vegetable and that it was cooked. Rabbenai infers from the mishna that cooked vegetables keep “Who creates the fruit of the ground”, so cooking makes no difference to the blessing. The flags mark that the food was changed by fire and that it keeps its blessing. As bread, changed by fire, keeps a special blessing, so vegetables changed by fire keep theirs; the inference needs both. -/
namespace Talmud.RavnaiOnCookedVegetables
open Catalog

def words : List String := ["ועל", "הירקות", "אומר", "וכו':", "קתני", "ירקות", "דומיא", "דפת", "מה", "פת", "שנשתנה", "ע\"י", "האור", "אף", "ירקות", "נמי", "שנשתנו", "ע\"י", "האור", "אמר", "רבנאי", "משמיה", "דאביי", "זאת", "אומרת", "שלקות", "מברכין", "עליהן", "בורא", "פרי", "האדמה", "(ממאי", "מדקתני", "ירקות", "דומיא", "דפת)"]

abbrev blessingAdama (vegetable cooked : Bool) : Bool := vegetable
abbrev likeBread (changedByFire keepsBlessing : Bool) : Bool := changedByFire && keepsBlessing

def inPassage (p : Person) : Bool :=
  if p = «ravnai» then decide ((words.drop 20).take 1 = ["רבנאי"]) else
  if p = «abaye» then decide ((words.drop 22).take 1 = ["דאביי"]) else
  false

theorem textualCase (v c : Bool) :
    (inPassage «ravnai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 25).take 6 = ["שלקות", "מברכין", "עליהן", "בורא", "פרי", "האדמה"]) ∧
    (blessingAdama v c = blessingAdama v false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases c <;> decide

theorem consequence (f k : Bool) :
    (inPassage «ravnai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 4 = ["קתני", "ירקות", "דומיא", "דפת"]) ∧
    (likeBread f k = true ↔ f = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases k <;> decide

end Talmud.RavnaiOnCookedVegetables
