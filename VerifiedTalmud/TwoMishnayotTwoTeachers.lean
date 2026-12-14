import VerifiedTalmud.Catalog
/-! 19a:10. True records that the doubtful vow binds. The positions come from the teaching about the heap of grain cited next. A contradiction needs one teacher behind two differing rulings. The answer gives each mishna its own teacher. -/
namespace Talmud.TwoMishnayotTwoTeachers
open Catalog

def words : List String := ["אלא", "הא", "רבי", "יהודה", "והא", "רבי", "שמעון"]

abbrev doubtfulNazirBound (p : Person) : Option Bool := if p = «rabbi-yehudah-b-ilai» then some false else if p = «shimon-bar-yochai» then some true else none
abbrev contradiction (sameTeacher rulingsDiffer : Bool) := sameTeacher && rulingsDiffer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["רבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["אלא", "הא", "רבי", "יהודה"]) ∧
    (doubtfulNazirBound «rabbi-yehudah-b-ilai» = some false ∧ doubtfulNazirBound «shimon-bar-yochai» = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 3 = ["והא", "רבי", "שמעון"]) ∧
    (contradiction false d = false ∧ (contradiction true d = true ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoMishnayotTwoTeachers
