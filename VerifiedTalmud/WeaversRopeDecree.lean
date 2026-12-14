import VerifiedTalmud.Catalog
/-! 113a:2–3. A true flag marks a permanent knot. The Rabbis decree on account of ordinary rope and Rabbi Yehuda does not. -/
namespace Talmud.WeaversRopeDecree
open Catalog

def paragraph2 : List String := ["מתני׳", "קושרין", "דלי", "בפסקיא", "אבל", "לא", "בחבל", "רבי", "יהודה", "מתיר", "כלל", "אמר", "רבי", "יהודה", "כל", "קשר", "שאינו", "של", "קיימא", "אין", "חייבין", "עליו:"]
def paragraph3 : List String := ["גמ׳", "חבל", "דמאי", "אי", "לימא", "חבל", "דעלמא", "רבי", "יהודה", "מתיר", "קשר", "של", "קיימא", "הוא", "אלא", "חבל", "דגרדי", "למימרא", "דרבנן", "סברי", "גזרינן", "חבל", "דגרדי", "אטו", "חבל", "דעלמא", "ורבי", "יהודה", "סבר", "לא", "גזרינן"]

def words : List String := paragraph2 ++ paragraph3
abbrev liable (permanent : Bool) := permanent
abbrev sagesDecree (_weaver : Bool) := true
abbrev yehudaDecrees (_weaver : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 1 = ["יהודה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 8 = ["כל", "קשר", "שאינו", "של", "קיימא", "אין", "חייבין", "עליו:"]) ∧
    (liable p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 42).take 6 = ["גזרינן", "חבל", "דגרדי", "אטו", "חבל", "דעלמא"]) ∧
    (sagesDecree w ≠ yehudaDecrees w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WeaversRopeDecree
