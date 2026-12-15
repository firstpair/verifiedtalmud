import VerifiedTalmud.Catalog
/-! 98a:9. The flags mark that the wine soured, that the shopkeeper moved the tap, and that market day has come. Rava requires the seller to take it back only if neither the tap moved nor market day came. Rava is the Amora. The first flag marks a half, the second a third. Rava speaks of a barrel that soured after half or a third was sold. -/
namespace Talmud.WineThatSoursAtTheShopkeeper
open Catalog

def words : List String := ["אמר", "רבא", "האי", "מאן", "דזבין", "ליה", "חביתא", "דחמרא", "לחנואה", "אדעתא", "לסבוייה", "ותקיף", "אפלגא", "או", "אתילתא", "דינא", "הוא", "דמקבל", "לה", "מיניה", "ולא", "אמרן", "אלא", "דלא", "שני", "בברזא", "אבל", "שני", "בברזא", "לא", "ולא", "אמרן", "אלא", "דלא", "מטא", "יומא", "דשוקא", "אבל", "מטא", "יומא", "דשוקא", "לא"]

abbrev returnable (soured changedTap marketDay : Bool) : Bool := soured && !changedTap && !marketDay
abbrev sourFraction (half third : Bool) : Bool := half || third

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (t m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 20).take 6 = ["ולא", "אמרן", "אלא", "דלא", "שני", "בברזא"]) ∧
    (returnable true t m = (!t && !m)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases m <;> decide

theorem consequence (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 4 = ["ותקיף", "אפלגא", "או", "אתילתא"]) ∧
    (sourFraction true t = true ∧ sourFraction false t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WineThatSoursAtTheShopkeeper
