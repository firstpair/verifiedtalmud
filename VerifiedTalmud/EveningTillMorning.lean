import VerifiedTalmud.Catalog
/-! 59a:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.EveningTillMorning
open Catalog

def words : List String := ["דבר", "אחר", "אין", "לך", "עבודה", "שכשירה", "מערב", "עד", "בוקר", "אלא", "זו", "בלבד", "מאי", "טעמא", "אמר", "קרא", "(שמות", "כז,", "כא)", "יערוך", "אותו", "אהרן", "ובניו", "מערב", "עד", "בקר", "אותו", "מערב", "עד", "בוקר", "ואין", "דבר", "אחר", "מערב", "עד", "בוקר"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «aaron» then atWords ["אהרן"] else
  []

theorem text :
    witness «aaron» = [21] ∧
    atWords ["אהרן", "ובניו"] = [21] ∧
    atWords ["מערב", "עד", "בקר"] = [23] ∧
    atWords ["מערב", "עד", "בוקר"] = [6, 27, 33] := by decide

theorem exclusion :
    witness «aaron» = [21] ∧
    atWords ["אותו"] = [20, 26] ∧
    atWords ["ואין", "דבר", "אחר", "מערב", "עד", "בוקר"] = [30] := by decide

end Talmud.EveningTillMorning
