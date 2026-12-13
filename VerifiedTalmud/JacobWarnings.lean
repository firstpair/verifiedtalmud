import VerifiedTalmud.Catalog
/-! 30a:7. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.JacobWarnings
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "אדא", "בר", "אהבה", "ממאי", "דכי", "קא", "מזהר", "להו", "יעקב", "לבניה", "על", "צינים", "ופחים", "דבידי", "שמים", "נינהו", "דלמא", "על", "אריא", "וגנבי", "דבידי", "אדם", "נינהו", "אטו", "יעקב", "אהא", "אזהר", "אהא", "לא", "אזהר", "יעקב", "על", "כל", "מילי", "אזהר"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «jacob» then atWords ["יעקב"] else
  []

theorem premise :
    witness «jacob» = [11, 27, 33] ∧
    atWords ["על", "צינים", "ופחים"] = [13] ∧
    atWords ["על", "אריא", "וגנבי"] = [20] := by decide

theorem analysis :
    witness «jacob» = [11, 27, 33] ∧
    atWords ["אטו", "יעקב", "אהא", "אזהר", "אהא", "לא", "אזהר"] = [26] ∧
    atWords ["יעקב", "על", "כל", "מילי", "אזהר"] = [33] := by decide

end Talmud.JacobWarnings
