import VerifiedTalmud.Catalog
/-! 28b:17. Split both unpointed words into letters, preserving the spelling cited in Habakkuk. Compare the final three letters after accounting for the extra yod. -/
namespace Talmud.PathsAndLawsInTheSchoolOfEliyahu
open Catalog

def words : List String := ["תנא", "דבי", "אליהו", "כל", "השונה", "הלכות", "מובטח", "לו", "שהוא", "בן", "עולם", "הבא", "שנאמר", "(חבקוק", "ג,", "ו)", "הליכות", "עולם", "לו", "אל", "תקרי", "הליכות", "אלא", "הלכות"]

abbrev paths := ["ה","ל","י","כ","ו","ת"]
abbrev laws := ["ה","ל","כ","ו","ת"]

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 2).take 1 = ["אליהו"]) else
  if p = «habakkuk» then decide ((words.drop 13).take 1 = ["(חבקוק"]) else
  false

theorem textualCase  :
    (inPassage «elijah» = true ∧
     inPassage «habakkuk» = true ∧
     (words.drop 16).take 8 = ["הליכות", "עולם", "לו", "אל", "תקרי", "הליכות", "אלא", "הלכות"]) ∧
    (paths.take 2 ++ paths.drop 3 = laws ∧ paths[2]? = some "י") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «elijah» = true ∧
     inPassage «habakkuk» = true ∧
     (words.drop 3).take 3 = ["כל", "השונה", "הלכות"] ∧
     (words.drop 19).take 5 = ["אל", "תקרי", "הליכות", "אלא", "הלכות"]) ∧
    (paths.drop 3 = laws.drop 2 ∧ laws.drop 2 = ["כ","ו","ת"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PathsAndLawsInTheSchoolOfEliyahu
