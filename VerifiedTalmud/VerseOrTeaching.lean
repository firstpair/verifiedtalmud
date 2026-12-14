import VerifiedTalmud.Catalog
/-! 8a:14. The flag marks content already explicit in the verse. The Gemara asks this rhetorically. -/
namespace Talmud.VerseOrTeaching
open Catalog

def words : List String := ["לא", "רב", "חסדא", "קראי", "אתא", "לאשמועינן"]

abbrev informs (inVerse : Bool) := !inVerse

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 1 = ["חסדא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 1).take 3 = ["רב", "חסדא", "קראי"]) ∧
    (informs v = true ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 4).take 2 = ["אתא", "לאשמועינן"]) ∧
    (v = true → informs v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.VerseOrTeaching
