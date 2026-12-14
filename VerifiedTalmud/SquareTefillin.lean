import VerifiedTalmud.Catalog
/-! 35a:11–12. Let the length and the width be equal, as in a square. A true flag marks a round case; Rav Pappa limits that Mishnah to one shaped like a nut. -/
namespace Talmud.SquareTefillin
open Catalog

def paragraph11 : List String := ["תנא", "תפילין", "מרובעות", "הלכה", "למשה", "מסיני", "אמר", "רב", "פפא", "בתפרן", "ובאלכסונן"]
def paragraph12 : List String := ["לימא", "מסייע", "ליה", "העושה", "תפילתו", "עגולה", "סכנה", "ואין", "בה", "מצוה", "אמר", "רב", "פפא", "מתני'", "דעבידא", "כי", "אמגוזא"]

def words : List String := paragraph11 ++ paragraph12
abbrev valid (round : Bool) := !round

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 4).take 2 = ["למשה", "מסיני"]) else
  if p = «rav-pappa» then decide ((words.drop 6).take 4 = ["אמר", "רב", "פפא", "בתפרן"]) else
  false

theorem textualCase (l w : Nat) :
    (inPassage «moses» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 1).take 5 = ["תפילין", "מרובעות", "הלכה", "למשה", "מסיני"]) ∧
    (l = w → l + w = 2 * l) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r : Bool) :
    (inPassage «moses» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 14).take 7 = ["העושה", "תפילתו", "עגולה", "סכנה", "ואין", "בה", "מצוה"]) ∧
    (valid r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SquareTefillin
