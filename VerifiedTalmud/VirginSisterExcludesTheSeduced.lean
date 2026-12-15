import VerifiedTalmud.Catalog
/-! 60a:13. The flags mark that the sister is a virgin and that she was raped or seduced. The verse excludes one raped or seduced. Rabbi Meir is written ר״מ; Rabbi Yehuda is the Tanna Rabbi Yehuda bar Ilai. Same flags. He may defile himself only for a virgin sister not raped or seduced. -/
namespace Talmud.VirginSisterExcludesTheSeduced
open Catalog

def words : List String := ["מאי", "טעמא", "דר\"מ", "ור'", "יהודה", "דדרשי", "הכי", "(ויקרא", "כא,", "ג)", "ולאחותו", "הבתולה", "פרט", "לאנוסה", "ומפותה"]

abbrev mayDefile (virgin rapedOrSeduced : Bool) : Bool := virgin && !rapedOrSeduced

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["דר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 1 = ["יהודה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 5 = ["ולאחותו", "הבתולה", "פרט", "לאנוסה", "ומפותה"]) ∧
    (mayDefile v true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 2 = ["דדרשי", "הכי"]) ∧
    (mayDefile v s = true → v = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases s <;> decide

end Talmud.VirginSisterExcludesTheSeduced
