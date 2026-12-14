import VerifiedTalmud.Catalog
/-! 75b:13. The first flag marks a cut like a quill and the second the view of Rav Huna. For Rav Huna a quill-shaped cut is fit and a gutter-shaped cut unfit, since the air reaches the open gutter. Rav Ḥisda reverses the rule: a gutter-shaped cut is fit and a quill-shaped one unfit, since the quill cut leaves the tip scraped. The two views always disagree. -/
namespace Talmud.QuillAndGutterCut
open Catalog

def words : List String := ["א\"ר", "הונא", "כקולמוס", "כשרה", "כמרזב", "פסולה", "האי", "שליט", "בה", "אוירא", "והאי", "לא", "שליט", "בה", "אוירא", "ורב", "חסדא", "אמר", "כמרזב", "כשרה", "כקולמוס", "פסולה", "האי", "גריד", "והאי", "לא", "גריד"]

abbrev fitAfterCut (quill hunaView : Bool) := if hunaView then quill else !quill

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 1 = ["הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 15).take 3 = ["ורב", "חסדא", "אמר"]) else
  false

theorem textualCase (q : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 2).take 4 = ["כקולמוס", "כשרה", "כמרזב", "פסולה"]) ∧
    (fitAfterCut q true = q) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (q : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 15).take 7 = ["ורב", "חסדא", "אמר", "כמרזב", "כשרה", "כקולמוס", "פסולה"]) ∧
    (fitAfterCut q false = !q ∧ fitAfterCut q true ≠ fitAfterCut q false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.QuillAndGutterCut
