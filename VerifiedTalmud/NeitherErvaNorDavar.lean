import VerifiedTalmud.Catalog
/-! 90a:12. The flags mark that he found unseemly conduct (ערוה) and some other matter (דבר). Beit Hillel’s grounds are either one; Rav Pappa asks about the case with neither. No: with neither ground the verse’s reasons are absent, which is why he asks. -/
namespace Talmud.NeitherErvaNorDavar
open Catalog

def words : List String := ["אמר", "ליה", "רב", "פפא", "לרבא", "לא", "מצא", "בה", "לא", "ערוה", "ולא", "דבר", "מהו"]

abbrev grounds (erva davar : Bool) : Bool := erva || davar

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «rava» then decide ((words.drop 4).take 1 = ["לרבא"]) else
  false

theorem textualCase (e d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 8 = ["לא", "מצא", "בה", "לא", "ערוה", "ולא", "דבר", "מהו"]) ∧
    (grounds e d = false ↔ e = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases d <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["אמר", "ליה", "רב", "פפא", "לרבא"]) ∧
    (grounds false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeitherErvaNorDavar
