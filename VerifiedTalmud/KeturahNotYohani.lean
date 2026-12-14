import VerifiedTalmud.Catalog
/-! 62b:1. The flags mark a deliberate error by the teacher and nephews who know the verse. Only an error drew a word from them. They corrected him to Keturah and said nothing else, so he called them children of Keturah. Without the error they stay silent. -/
namespace Talmud.KeturahNotYohani
open Catalog

def words : List String := ["(בראשית", "כה,", "ד)", "בני", "קטורה", "בני", "אחתיה", "דרבי", "טרפון", "הוו", "יתבי", "קמיה", "דרבי", "טרפון", "פתח", "ואמר", "(בראשית", "כה,", "א)", "ויוסף", "אברהם", "ויקח", "אשה", "ושמה", "יוחני", "אמרי", "ליה", "קטורה", "כתיב", "קרי", "עליהם", "בני", "קטורה"]

abbrev spoke (teacherErred studentsAlert : Bool) := teacherErred && studentsAlert

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 7).take 3 = ["דרבי", "טרפון", "הוו"]) else
  if p = «abraham» then decide ((words.drop 19).take 2 = ["ויוסף", "אברהם"]) else
  if p = «keturah» then decide ((words.drop 27).take 2 = ["קטורה", "כתיב"]) else
  false

theorem textualCase (e a : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «abraham» = true ∧
     inPassage «keturah» = true ∧
     (words.drop 19).take 6 = ["ויוסף", "אברהם", "ויקח", "אשה", "ושמה", "יוחני"]) ∧
    (spoke e a = true ↔ e = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «abraham» = true ∧
     inPassage «keturah» = true ∧
     (words.drop 25).take 4 = ["אמרי", "ליה", "קטורה", "כתיב"]) ∧
    (spoke false a = false ∧ spoke true true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.KeturahNotYohani
