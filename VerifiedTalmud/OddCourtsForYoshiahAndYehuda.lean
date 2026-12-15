import VerifiedTalmud.Catalog
/-! 3b:11. The first flag marks Rabbi Yoshiya’s view, the second the Great Sanhedrin. Rabbi Yehuda rejects the rule only for the Great Sanhedrin, holding it for other courts. He rejects the rule in other courts too. -/
namespace Talmud.OddCourtsForYoshiahAndYehuda
open Catalog

def words : List String := ["דרבי", "יאשיה", "עדיפא", "מדר'", "יהודה", "דאילו", "ר'", "יהודה", "בסנהדרי", "גדולה", "הוא", "דלית", "ליה", "הא", "בשאר", "בי", "דינא", "אית", "ליה", "ור'", "יאשיה", "בשאר", "בי", "דינא", "נמי", "לית", "ליה", "ואלא", "האי", "לנטות", "מאי", "עביד", "ליה", "מוקים", "לה", "בדיני", "נפשות"]

abbrev requiresOdd (followsYoshiah greatCourt : Bool) : Bool := !followsYoshiah && !greatCourt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 0).take 2 = ["דרבי", "יאשיה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["מדר'", "יהודה"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["דרבי", "יאשיה", "עדיפא", "מדר'", "יהודה"]) ∧
    (requiresOdd false g = !g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 8 = ["ור'", "יאשיה", "בשאר", "בי", "דינא", "נמי", "לית", "ליה"]) ∧
    (requiresOdd true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OddCourtsForYoshiahAndYehuda
