import VerifiedTalmud.Catalog
/-! 45a:10. A true flag marks a hidden sheaf. The passage uses this dispute to ask whose view the Mishnah about a concealed corpse follows. The Sages read the same word as including what is hidden. -/
namespace Talmud.HiddenCorpseAndSheaf
open Catalog

def words : List String := ["נמצא", "טמון", "בגל", "או", "תלוי", "באילן", "לימא", "מתניתין", "ר'", "יהודה", "היא", "ולא", "רבנן", "דתניא", "(דברים", "כד,", "יט)", "ושכחת", "עומר", "בשדה", "פרט", "לטמון", "דברי", "רבי", "יהודה", "וחכ\"א", "בשדה", "לרבות", "את", "הטמון"]

abbrev yehudaIncludes (hidden : Bool) := !hidden
abbrev sagesInclude (_hidden : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 22).take 3 = ["דברי", "רבי", "יהודה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 8 = ["ושכחת", "עומר", "בשדה", "פרט", "לטמון", "דברי", "רבי", "יהודה"]) ∧
    (yehudaIncludes h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 4 = ["בשדה", "לרבות", "את", "הטמון"]) ∧
    (yehudaIncludes h ≠ sagesInclude h ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HiddenCorpseAndSheaf
