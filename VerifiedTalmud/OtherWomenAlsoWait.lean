import VerifiedTalmud.Catalog
/-! 42a:5. Three months. The Gemara asks. -/
namespace Talmud.OtherWomenAlsoWait
open Catalog

def words : List String := ["וכן", "שאר", "כל", "הנשים:", "בשלמא", "יבמה", "כדאמרן", "אלא", "שאר", "כל", "הנשים", "אמאי"]

abbrev months3496 : Nat := 3

theorem textualCase  :
    ((words.drop 0).take 4 = ["וכן", "שאר", "כל", "הנשים:"]) ∧
    (months3496 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["אלא", "שאר", "כל", "הנשים", "אמאי"]) ∧
    (months3496 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OtherWomenAlsoWait
