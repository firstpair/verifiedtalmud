import VerifiedTalmud.Catalog
/-! 14b:16. Three handbreadths; on his view a narrower post is invalid. The first flag marks a width of three, the second that one follows him. It does not, neither on brine nor on side posts; any width suffices. -/
namespace Talmud.WidthOfSidePostsNotLikeRabbiYosei
open Catalog

def words : List String := ["ר'", "יוסי", "אומר", "רחבן", "ג'", "טפחים:", "אמר", "רב", "יוסף", "אמר", "רב", "יהודה", "אמר", "שמואל", "אין", "הלכה", "כר'", "יוסי", "לא", "בהילמי", "ולא", "בלחיין"]

abbrev postValid (atLeastThree followYosei : Bool) := !followYosei || atLeastThree

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 7).take 3 = ["רב", "יוסף", "אמר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 10).take 3 = ["רב", "יהודה", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 2 = ["שמואל", "אין"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 3 = ["יוסי", "אומר", "רחבן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 3 = ["אומר", "רחבן", "ג'"]) ∧
    (postValid w true = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 8 = ["אין", "הלכה", "כר'", "יוסי", "לא", "בהילמי", "ולא", "בלחיין"]) ∧
    (postValid w false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WidthOfSidePostsNotLikeRabbiYosei
