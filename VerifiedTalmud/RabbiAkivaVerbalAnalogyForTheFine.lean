import VerifiedTalmud.Catalog
/-! 38a:11. The flags mark that the girl is a young woman (not a grown woman) and that she is a virgin. Rabbi Akiva uses “who was not betrothed” for a verbal analogy and “virgin” to exclude a non-virgin from the fine. A non-virgin is excluded, so the fine is due only for a virgin young woman. -/
namespace Talmud.RabbiAkivaVerbalAnalogyForTheFine
open Catalog

def words : List String := ["ור\"ע", "מאי", "חזית", "דאשר", "לא", "אורשה", "לג\"ש", "ובתולה", "למעוטי", "בעולה"]

abbrev fineDue (young virgin : Bool) : Bool := young && virgin

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 1 = ["ור\"ע"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 6 = ["מאי", "חזית", "דאשר", "לא", "אורשה", "לג\"ש"]) ∧
    (fineDue y false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 7).take 3 = ["ובתולה", "למעוטי", "בעולה"]) ∧
    (fineDue true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.RabbiAkivaVerbalAnalogyForTheFine
