import VerifiedTalmud.Catalog
/-! 9a:2. The flags record a prior agreement among the butchers and the tearing of the hide. This models the ruling as reported before it is challenged. Compare the same act with and without the agreement. The passage continues with an objection to this ruling. -/
namespace Talmud.ButchersTornHide
open Catalog

def words : List String := ["הנהו", "בי", "תרי", "טבחי", "דעבדי", "עניינא", "בהדי", "הדדי", "דכל", "מאן", "דעביד", "ביומא", "דחבריה", "נקרעוה", "למשכיה", "אזל", "חד", "מנייהו", "עבד", "ביומא", "דחבריה", "קרעו", "למשכיה", "אתו", "לקמיה", "דרבא", "חייבינהו", "רבא", "לשלומי"]

abbrev owes (agreed tore : Bool) := tore

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 25).take 1 = ["דרבא"]) else
  false

theorem textualCase (a t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 26).take 3 = ["חייבינהו", "רבא", "לשלומי"]) ∧
    (owes a t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 7 = ["דכל", "מאן", "דעביד", "ביומא", "דחבריה", "נקרעוה", "למשכיה"]) ∧
    (owes true t = owes false t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ButchersTornHide
