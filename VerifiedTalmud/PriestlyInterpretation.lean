import VerifiedTalmud.Catalog
/-! 103a:12. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.PriestlyInterpretation
open Catalog

def words : List String := ["אמר", "לו", "רבי", "נחמיה", "ואמרי", "לה", "ר\"ש", "אם", "כן", "ביטלת", "מדרשו", "של", "יהוידע", "הכהן", "דתניא", "זה", "מדרש", "דרש", "יהוידע", "הכהן", "(ויקרא", "ה,", "יט)", "אשם", "הוא", "אשם", "אשם", "לה'", "כל", "שבא", "משום", "חטאת", "ומשום", "אשם", "ילקח", "בו", "עולות", "הבשר", "לשם", "עורה", "לכהנים"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-nehemiyah» then atWords ["רבי", "נחמיה"] else
  if p = «shimon-bar-yochai» then atWords ["ר\"ש"] else
  if p = «yehoyada» then atWords ["יהוידע", "הכהן"] else
  []

theorem alternative :
    witness «rabbi-nehemiyah» = [2] ∧
    witness «shimon-bar-yochai» = [6] ∧
    witness «yehoyada» = [12, 18] ∧
    atWords ["ואמרי", "לה"] = [4] ∧
    atWords ["ביטלת", "מדרשו", "של"] = [9] ∧
    atWords ["יהוידע", "הכהן"] = [12, 18] := by decide

theorem proceeds :
    witness «yehoyada» = [12, 18] ∧
    atWords ["ילקח", "בו", "עולות"] = [34] ∧
    atWords ["הבשר", "לשם"] = [37] ∧
    atWords ["עורה", "לכהנים"] = [39] := by decide

end Talmud.PriestlyInterpretation
