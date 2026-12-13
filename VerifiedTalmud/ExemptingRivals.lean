import VerifiedTalmud.Catalog
/-! 8a:17. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ExemptingRivals
open Catalog

def words : List String := ["אמר", "רב", "אשי", "מתני'", "נמי", "דיקא", "דקתני", "חמש", "עשרה", "נשים", "פוטרות", "צרותיהן", "ואילו", "פטורות", "ופוטרות", "לא", "קתני", "שמע", "מינה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-ashi» then atWords ["רב", "אשי"] else
  []

theorem active :
    witness «rav-ashi» = [1] ∧
    atWords ["חמש", "עשרה", "נשים", "פוטרות", "צרותיהן"] = [7] := by decide

theorem absent :
    witness «rav-ashi» = [1] ∧
    atWords ["ואילו", "פטורות", "ופוטרות"] = [12] ∧
    atWords ["לא", "קתני"] = [15] := by decide

end Talmud.ExemptingRivals
