import VerifiedTalmud.Catalog
/-! 44a:12. One who betrothed a woman forbidden to him, such as a widow to a High Priest, is the fearful one who returns from war; the function gives Rabbi Yosei’s classification. Only the forbidden matches are the fearful one; in the model nobody is classed so for a permitted betrothal. -/
namespace Talmud.ForbiddenBetrothalsAreTheFearful
open Catalog

def words : List String := ["רבי", "יוסי", "אומר", "אלמנה", "לכהן", "גדול", "גרושה", "וחלוצה", "לכהן", "הדיוט", "ממזרת", "ונתינה", "לישראל", "בת", "ישראל", "לממזר", "ולנתין", "הרי", "הוא", "הירא", "ורך", "הלבב"]

abbrev returnsAsFearful (sage : Person) (forbiddenMatch : Bool) : Bool := decide (sage = «rabbi-yose-b-chalafta») && forbiddenMatch

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 3 = ["אלמנה", "לכהן", "גדול"]) ∧
    (returnsAsFearful «rabbi-yose-b-chalafta» true = true ∧ returnsAsFearful «rabbi-yose-b-chalafta» false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Person) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 17).take 5 = ["הרי", "הוא", "הירא", "ורך", "הלבב"]) ∧
    (returnsAsFearful p false = false) := by
  refine ⟨by decide, ?_⟩
  simp [returnsAsFearful]

end Talmud.ForbiddenBetrothalsAreTheFearful
