import VerifiedTalmud.Catalog
/-! 6a:12. Keep the opening public-domain question apart from the citation introduced by the fourth word. Locate the attribution at the boundary. No answer about the public domain follows it in this paragraph. -/
namespace Talmud.AQuestionAboutEnclosingThePublicDomain
open Catalog

def words : List String := ["ורה\"ר", "מי", "מיערבא", "והתניא", "יתר", "על", "כן", "א\"ר", "יהודה"]

abbrev question := words.take 3
abbrev introduction := words.drop 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["א\"ר", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 3 = ["ורה\"ר", "מי", "מיערבא"]) ∧
    (question.length = 3 ∧ introduction.head? = some "והתניא") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 5 = ["יתר", "על", "כן", "א\"ר", "יהודה"]) ∧
    (introduction.drop 4 = ["א\"ר","יהודה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AQuestionAboutEnclosingThePublicDomain
