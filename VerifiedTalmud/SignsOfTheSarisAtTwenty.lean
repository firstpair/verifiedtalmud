import VerifiedTalmud.Catalog
/-! 80a:14–15. The flag marks the signs of a saris, the number his age. No action is taken on the signs until he is twenty, so at nineteen he is not treated as a saris whatever the signs. The flags mark a viable child and Shabbat. The baraita treats the eighth-month child as a stone that may not be moved on Shabbat, since it is presumed not viable; the Gemara must therefore explain Rabbi Abbahu’s list. -/
namespace Talmud.SignsOfTheSarisAtTwenty
open Catalog

def paragraph14 : List String := ["אמר", "רבי", "אבהו", "סימני", "סריס", "ואילונית", "ובן", "שמנה", "אין", "עושין", "בהן", "מעשה", "עד", "שיהו", "בן", "עשרים"]
def paragraph15 : List String := ["ובן", "שמנה", "מי", "קחיי", "והתניא", "בן", "שמנה", "הרי", "הוא", "כאבן", "ואסור", "לטלטלו", "אבל", "אמו", "שוחה", "עליו", "ומניקתו"]

def words : List String := paragraph14 ++ paragraph15
abbrev treatedAsSaris (signs : Bool) (age : Nat) : Bool := signs && decide (20 ≤ age)
abbrev mayMove (viable shabbat : Bool) : Bool := viable || !shabbat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 2 = ["רבי", "אבהו"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 8).take 8 = ["אין", "עושין", "בהן", "מעשה", "עד", "שיהו", "בן", "עשרים"]) ∧
    (treatedAsSaris s 19 = false ∧ treatedAsSaris true 20 = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 21).take 7 = ["בן", "שמנה", "הרי", "הוא", "כאבן", "ואסור", "לטלטלו"]) ∧
    (mayMove false true = false ∧ mayMove true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SignsOfTheSarisAtTwenty
