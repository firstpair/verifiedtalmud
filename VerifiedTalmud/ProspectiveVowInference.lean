import VerifiedTalmud.Catalog
/-! 75b:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ProspectiveVowInference
open Catalog

def words : List String := ["מאי", "ת\"ש", "אמר", "רבי", "אליעזר", "אם", "הפר", "נדרים", "שבאו", "לכלל", "איסור", "לא", "יפר", "נדרים", "שלא", "באו", "לכלל", "איסור", "שמע", "מינה", "לא", "חלין"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-eliezer-b-hyrcanus» then atWords ["רבי", "אליעזר"] else
  []

theorem stages :
    witness «rabbi-eliezer-b-hyrcanus» = [3] ∧
    atWords ["נדרים", "שבאו", "לכלל", "איסור"] = [7] ∧
    atWords ["נדרים", "שלא", "באו", "לכלל", "איסור"] = [13] := by decide

theorem inference :
    witness «rabbi-eliezer-b-hyrcanus» = [3] ∧
    atWords ["לכלל", "איסור"] = [9, 16] ∧
    atWords ["שמע", "מינה", "לא", "חלין"] = [18] := by decide

end Talmud.ProspectiveVowInference
