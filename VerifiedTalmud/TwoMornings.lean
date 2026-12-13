import VerifiedTalmud.Catalog
/-! 86b:5. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TwoMornings
open Catalog

def words : List String := ["אלא)", "אמר", "רבי", "יוחנן", "ממשמע", "שנאמר", "כל", "הלילה", "איני", "יודע", "שעד", "הבקר", "מה", "תלמוד", "לומר", "עד", "בקר", "תן", "בקר", "לבקרו", "של", "לילה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yochanan-b-napacha» then atWords ["רבי", "יוחנן"] else
  []

theorem premise :
    witness «rabbi-yochanan-b-napacha» = [2] ∧
    atWords ["כל", "הלילה"] = [6] ∧
    atWords ["שעד", "הבקר"] = [10] ∧
    atWords ["מה", "תלמוד", "לומר", "עד", "בקר"] = [12] := by decide

theorem analysis :
    witness «rabbi-yochanan-b-napacha» = [2] ∧
    atWords ["עד", "בקר"] = [15] ∧
    atWords ["תן", "בקר", "לבקרו", "של", "לילה"] = [17] := by decide

end Talmud.TwoMornings
