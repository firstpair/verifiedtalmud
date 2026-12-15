import VerifiedTalmud.Catalog
/-! 14b:11. After the reporting verb and four words naming the speaker, the question asks why the Shema section came first. The only remaining word is the abbreviation for the continuation. No particular rationale follows in this heading. -/
namespace Talmud.ThePriorityQuestionOfYehoshuaBenKorha
open Catalog

def words : List String := ["אמר", "ר'", "יהושע", "בן", "קרחה", "למה", "קדמה", "פרשת", "שמע", "וכו':"]

abbrev speaker78 := (words.drop 1).take 4
abbrev question78 := (words.drop 5).take 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 1).take 4 = ["ר'", "יהושע", "בן", "קרחה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 0).take 5 = ["אמר", "ר'", "יהושע", "בן", "קרחה"] ∧
     (words.drop 5).take 4 = ["למה", "קדמה", "פרשת", "שמע"]) ∧
    (speaker78.length = 4 ∧ question78.drop 2 = (words.drop 7).take 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 5).take 5 = ["למה", "קדמה", "פרשת", "שמע", "וכו':"]) ∧
    (words.drop (1 + speaker78.length + question78.length) = [words.getLast! ] ∧ words.length = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThePriorityQuestionOfYehoshuaBenKorha
