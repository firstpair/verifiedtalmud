import VerifiedTalmud.Catalog
/-! 3b:14. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.HumanInquirer
open Catalog

def words : List String := ["רב", "אמר", "מבעה", "זה", "אדם", "דכתיב", "(ישעיהו", "כא,", "יב)", "אמר", "שומר", "אתא", "בקר", "וגם", "לילה", "אם", "תבעיון", "בעיו"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav» then atWords ["רב", "אמר"] else
  []

theorem premise :
    witness «rav» = [0] ∧
    atWords ["מבעה", "זה", "אדם"] = [2] ∧
    atWords ["דכתיב"] = [5] := by decide

theorem analysis :
    witness «rav» = [0] ∧
    atWords ["אתא", "בקר", "וגם", "לילה"] = [11] ∧
    atWords ["אם", "תבעיון", "בעיו"] = [15] := by decide

end Talmud.HumanInquirer
