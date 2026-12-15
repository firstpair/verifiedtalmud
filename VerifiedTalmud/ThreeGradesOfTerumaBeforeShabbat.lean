import VerifiedTalmud.Catalog
/-! 20b:6. When the fourteenth of Nisan is Shabbat he permits one combined burning for the three statuses. The lists use a common order for comparison. He separates the three statuses. The contents agree with Rabbi Meir’s list once the group boundaries are removed. -/
namespace Talmud.ThreeGradesOfTerumaBeforeShabbat
open Catalog

def words : List String := ["דתניא", "י\"ד", "שחל", "להיות", "בשבת", "מבערין", "את", "הכל", "מלפני", "השבת", "ושורפין", "תרומות", "טמאות", "תלויות", "וטהורות", "דברי", "ר'", "מאיר", "ר'", "יוסי", "אומר", "טהורה", "בפני", "עצמה", "ותלויה", "בפני", "עצמה", "וטמאה", "בפני", "עצמה"]

abbrev groups (p : Person) : List (List String) := if p = «rabbi-meir» then [["pure","pending","impure"]] else [["pure"],["pending"],["impure"]]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 16).take 2 = ["ר'", "מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 18).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 8 = ["ושורפין", "תרומות", "טמאות", "תלויות", "וטהורות", "דברי", "ר'", "מאיר"]) ∧
    ((groups «rabbi-meir»).length = 1 ∧ (groups «rabbi-meir»).flatten.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 21).take 9 = ["טהורה", "בפני", "עצמה", "ותלויה", "בפני", "עצמה", "וטמאה", "בפני", "עצמה"]) ∧
    ((groups «rabbi-yose-b-chalafta»).length = 3 ∧ (groups «rabbi-yose-b-chalafta»).flatten = (groups «rabbi-meir»).flatten) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeGradesOfTerumaBeforeShabbat
