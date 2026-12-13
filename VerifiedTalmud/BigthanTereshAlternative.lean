import VerifiedTalmud.Catalog
/-! 7a:17. Test the evidentiary force of an alternative explanation. Either source of knowledge can account for the discovery in this model. -/
namespace Talmud.BigthanTereshAlternative
open Catalog

def words : List String := ["והא", "דרבי", "מאיר", "דלמא", "כרבי", "חייא", "בר", "אבא", "דאמר", "בגתן", "ותרש", "שני", "טרשיים", "היו"]

def explained (inspiration understood : Bool) := inspiration || understood

def inPassage (p : Person) : Bool :=
  if p = «bigthan-and-teresh» then decide ((words.drop 9).take 2 = ["בגתן", "ותרש"]) else
  if p = «rabbi-meir» then decide ((words.drop 1).take 2 = ["דרבי", "מאיר"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 4).take 4 = ["כרבי", "חייא", "בר", "אבא"]) else
  false

theorem countermodel  :
    (inPassage «bigthan-and-teresh» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 3).take 5 = ["דלמא", "כרבי", "חייא", "בר", "אבא"] ∧
     (words.drop 9).take 5 = ["בגתן", "ותרש", "שני", "טרשיים", "היו"]) ∧
    (explained false true = true ∧ explained true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem dependence (i u : Bool) (h : explained i u = true) :
    (inPassage «bigthan-and-teresh» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 0).take 4 = ["והא", "דרבי", "מאיר", "דלמא"] ∧
     (words.drop 11).take 3 = ["שני", "טרשיים", "היו"]) ∧
    (i = false → u = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases u <;> simp_all [explained]

end Talmud.BigthanTereshAlternative
