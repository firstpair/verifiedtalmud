import VerifiedTalmud.Catalog
/-! 76a:5. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.BarzilaiObjection
open Catalog

def words : List String := ["אלא", "אמר", "אביי", "מעברינן", "קמיה", "בגדי", "צבעונין", "אמר", "רבא", "אטו", "כ\"ע", "ברזילי", "הגלעדי", "הוא", "אלא", "מחוורתא", "כדשנין", "מעיקרא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «abaye» then atWords ["אביי"] else
  if p = «rava» then atWords ["רבא"] else
  if p = «barzilai-the-giladi» then atWords ["ברזילי", "הגלעדי"] else
  []

theorem challenge :
    witness «abaye» = [2] ∧
    witness «rava» = [8] ∧
    witness «barzilai-the-giladi» = [11] ∧
    atWords ["מעברינן", "קמיה", "בגדי", "צבעונין"] = [3] ∧
    atWords ["אטו", "כ\"ע", "ברזילי", "הגלעדי", "הוא"] = [9] := by decide

theorem earlier :
    witness «abaye» = [2] ∧
    witness «rava» = [8] ∧
    witness «barzilai-the-giladi» = [11] ∧
    atWords ["אלא"] = [0, 14] ∧
    atWords ["מחוורתא", "כדשנין", "מעיקרא"] = [15] := by decide

end Talmud.BarzilaiObjection
