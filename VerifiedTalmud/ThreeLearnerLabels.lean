import VerifiedTalmud.Catalog
/-! 22a:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ThreeLearnerLabels
open Catalog

def words : List String := ["אתמר", "קרא", "ושנה", "ולא", "שימש", "ת\"ח", "ר'", "אלעזר", "אומר", "הרי", "זה", "עם", "הארץ", "ר'", "שמואל", "בר", "נחמני", "אמר", "הרי", "זה", "בור", "ר'", "ינאי", "אומר", "ה\"ז", "כותי"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-elazar-b-pedat» then atWords ["אלעזר"] else
  if p = «rabbi-shmuel-b-nahmani» then atWords ["שמואל", "בר", "נחמני"] else
  if p = «rabbi-yannai» then atWords ["ינאי"] else
  []

theorem premise :
    witness «rabbi-elazar-b-pedat» = [7] ∧
    witness «rabbi-shmuel-b-nahmani» = [14] ∧
    witness «rabbi-yannai» = [22] ∧
    atWords ["קרא", "ושנה"] = [1] ∧
    atWords ["ולא", "שימש", "ת\"ח"] = [3] := by decide

theorem labels :
    witness «rabbi-elazar-b-pedat» = [7] ∧
    witness «rabbi-shmuel-b-nahmani» = [14] ∧
    witness «rabbi-yannai» = [22] ∧
    atWords ["הרי", "זה", "עם", "הארץ"] = [9] ∧
    atWords ["הרי", "זה", "בור"] = [18] ∧
    atWords ["ה\"ז", "כותי"] = [24] := by decide

end Talmud.ThreeLearnerLabels
