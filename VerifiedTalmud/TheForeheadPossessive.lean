import VerifiedTalmud.Catalog
/-! 8a:5. Rabbi Yehuda takes the possessive to require fitness for the forehead. An intact plate receives no further ruling from this exclusion. None denotes the absence of this derivation, leaving other sources open. -/
namespace Talmud.TheForeheadPossessive
open Catalog

def words : List String := ["ולר'", "יהודה", "נשבר", "הציץ", "מנא", "ליה", "נפקא", "ליה", "ממצח", "מצחו", "ור\"ש", "מצח", "מצחו", "לא", "משמע", "ליה"]

abbrev deriveHere (yehuda broken : Bool) : Option Bool := if yehuda && broken then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ולר'", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 1 = ["ור\"ש"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 4 = ["נשבר", "הציץ", "מנא", "ליה"] ∧
     (words.drop 6).take 4 = ["נפקא", "ליה", "ממצח", "מצחו"]) ∧
    (deriveHere true b = some false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 6 = ["ור\"ש", "מצח", "מצחו", "לא", "משמע", "ליה"]) ∧
    (deriveHere false b = none) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheForeheadPossessive
