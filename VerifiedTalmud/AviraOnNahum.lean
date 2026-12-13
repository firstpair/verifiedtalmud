import VerifiedTalmud.Catalog
/-! 7a:20. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.AviraOnNahum
open Catalog

def words : List String := ["דרש", "רב", "עוירא", "זימנין", "א\"ל", "משמיה", "דרב", "אמי", "וזימנין", "אמר", "לה", "משמיה", "דרב", "אסי", "מאי", "דכתיב", "(נחום", "א,", "יב)", "כה", "אמר", "ה'", "אם", "שלמים", "וכן", "רבים", "וכן", "נגוזו", "ועבר", "וגו'", "אם", "רואה", "אדם", "שמזונותיו", "מצומצמין", "יעשה", "מהן", "צדקה", "וכ\"ש", "כשהן", "מרובין"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-avira» then atWords ["רב", "עוירא"] else
  if p = «nachum» then atWords ["(נחום", "א,", "יב)"] else
  []

theorem transmitters :
    witness «rav-avira» = [1] ∧
    witness «nachum» = [16] ∧
    atWords ["משמיה", "דרב", "אמי"] = [5] ∧
    atWords ["משמיה", "דרב", "אסי"] = [11] := by decide

theorem giving :
    witness «rav-avira» = [1] ∧
    witness «nachum» = [16] ∧
    atWords ["שמזונותיו", "מצומצמין"] = [33] ∧
    atWords ["יעשה", "מהן", "צדקה"] = [35] ∧
    atWords ["וכ\"ש", "כשהן", "מרובין"] = [38] := by decide

end Talmud.AviraOnNahum
