import VerifiedTalmud.Catalog
/-! 3:8:2. Excluded. Please prosper us. -/
namespace Talmud.PleaseSaveUs
open Catalog

def words : List String := ["הלכה:", "הָא", "בְהוֹדוּ", "לֹא.", "לְהוֹצִיא.", "אַף", "בְּאָנָּא", "יי׳", "הַצְּלִיחָה", "נָּא."]

abbrev included3914 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 3 = ["הָא", "בְהוֹדוּ", "לֹא."]) ∧
    (included3914 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["אַף", "בְּאָנָּא", "יי׳", "הַצְּלִיחָה", "נָּא."]) ∧
    (included3914 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PleaseSaveUs
