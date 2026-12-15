import VerifiedTalmud.Catalog
/-! 4b:4. Model restoration of existing basins on the intermediate days. Hold all circumstances fixed except whether the basin already exists. -/
namespace Talmud.VineyardBasinsOnTheFestival
open Catalog

def words : List String := ["איני", "והא", "רב", "יהודה", "שרא", "לבני", "בר", "ציתאי", "למעבד", "בנכי", "לכרמיהון", "לא", "קשיא", "הא", "בחדתי", "הא", "בעתיקי:"]

abbrev allowed (existing : Bool) := existing

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 2).take 9 = ["רב", "יהודה", "שרא", "לבני", "בר", "ציתאי", "למעבד", "בנכי", "לכרמיהון"] ∧
     (words.drop 15).take 2 = ["הא", "בעתיקי:"]) ∧
    (allowed true = true ∧ allowed false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 11).take 6 = ["לא", "קשיא", "הא", "בחדתי", "הא", "בעתיקי:"]) ∧
    (allowed a = true → allowed b = false → a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.VineyardBasinsOnTheFestival
