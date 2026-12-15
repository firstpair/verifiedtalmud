import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 107a:7. The flag marks the speaker. Rav Yehuda said to Ravin bar Rav Naḥman, “Ravin my brother”: mine are yours and yours are mine. The flags mark that the tree leans over one’s field and that it stands on the boundary. The custom is that a tree on the boundary belongs to the side it leans toward. -/
namespace Talmud.MineAreYoursAndYoursAreMine
open Catalog

def words : List String := ["א\"ל", "רב", "יהודה", "לרבין", "בר", "ר\"נ", "רבין", "אחי", "הני", "דילי", "דילך", "ודילך", "דילי", "נהוג", "בני", "מצרא", "אילן", "הנוטה", "לכאן", "לכאן", "והנוטה", "לכאן"]

abbrev spokeTo (speaker : Bool) : Person := if speaker then «rav-yehudah-b-yechezkel» else «ravin-b-rav-nahman»
abbrev ownsFruit (leansToMine onBoundary : Bool) : Bool := leansToMine && onBoundary

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «ravin-b-rav-nahman» then decide ((words.drop 3).take 3 = ["לרבין", "בר", "ר\"נ"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «ravin-b-rav-nahman» = true ∧
     (words.drop 0).take 8 = ["א\"ל", "רב", "יהודה", "לרבין", "בר", "ר\"נ", "רבין", "אחי"]) ∧
    (spokeTo true = «rav-yehudah-b-yechezkel» ∧ spokeTo false = «ravin-b-rav-nahman») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «ravin-b-rav-nahman» = true ∧
     (words.drop 13).take 7 = ["נהוג", "בני", "מצרא", "אילן", "הנוטה", "לכאן", "לכאן"]) ∧
    (ownsFruit l b = true ↔ l = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases b <;> decide

end Talmud.MineAreYoursAndYoursAreMine
