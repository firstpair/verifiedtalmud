import VerifiedTalmud.Catalog
/-! 51b:22. Read through 52a.1. The Torah rule distinguishes the animal itself from its ashes. The second parameter denotes an additional restriction on ashes. The continuation explains successive enactments affecting the ashes. The animal’s status under the cited verse stays fixed. -/
namespace Talmud.TheHeiferAndItsAshesInTheMisuseQuestion
open Catalog

def words : List String := ["ועל", "פרה", "שלא", "יהא", "מועלין", "באפרה", "דאורייתא", "היא", "דתניא", "(במדבר", "יט,", "ט)", "חטא'", "היא", "מלמ'", "שמועלין", "בה", "היא", "בה", "מועלין"]

abbrev misuse127 (ashes ordinance : Bool) := !ashes || ordinance

theorem textualCase  :
    ((words.drop 0).take 8 = ["ועל", "פרה", "שלא", "יהא", "מועלין", "באפרה", "דאורייתא", "היא"]) ∧
    (misuse127 false false = true ∧ misuse127 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 14).take 6 = ["מלמ'", "שמועלין", "בה", "היא", "בה", "מועלין"]) ∧
    (misuse127 a true ≠ misuse127 a false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheHeiferAndItsAshesInTheMisuseQuestion
