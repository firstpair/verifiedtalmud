import VerifiedTalmud.Catalog
/-! 50b:5. Count one for each of Rav Yehuda, Rav Yosef, Rava and Rav Sheshet. Each flag marks one of the four substances as the one used. -/
namespace Talmud.FourPermittedCleansers
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "עפר", "לבינתא", "שרי", "אמר", "רב", "יוסף", "כוספא", "דיסמין", "שרי", "אמר", "רבא", "עפר", "פלפלי", "שרי", "אמר", "רב", "ששת", "ברדא", "שרי"]

abbrev washWith (brick jasmine pepper barda : Bool) := brick || jasmine || pepper || barda

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 8).take 1 = ["יוסף"]) else
  if p = «rava» then decide ((words.drop 13).take 1 = ["רבא"]) else
  if p = «rav-sheshet» then decide ((words.drop 19).take 1 = ["ששת"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 3).take 3 = ["עפר", "לבינתא", "שרי"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 20).take 2 = ["ברדא", "שרי"]) ∧
    (washWith a b c true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.FourPermittedCleansers
