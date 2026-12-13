import VerifiedTalmud.Catalog
/-! 2a:7. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.NaziriteHints
open Catalog

def words : List String := ["אמר", "רבא", "ואיתימא", "כדי", "חסורי", "מיחסרא", "והכי", "קתני", "כל", "כינויי", "נזירות", "כנזירות", "וידות", "נזירות", "כנזירות", "ואלו", "הן", "ידות", "האומר", "אהא", "הרי", "זה", "נזיר"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  []

theorem premise :
    witness «rava» = [1] ∧
    atWords ["ואיתימא", "כדי"] = [2] ∧
    atWords ["כל", "כינויי", "נזירות", "כנזירות"] = [8] ∧
    atWords ["וידות", "נזירות", "כנזירות"] = [12] := by decide

theorem analysis :
    witness «rava» = [1] ∧
    atWords ["ואלו", "הן", "ידות"] = [15] ∧
    atWords ["האומר", "אהא", "הרי", "זה", "נזיר"] = [18] := by decide

end Talmud.NaziriteHints
