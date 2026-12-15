import VerifiedTalmud.Catalog
/-! 59b:13. Compare the hypothetical restriction to items already touched with permission before or after contact. Take false to mean no contact yet in the compound-doubt case. -/
namespace Talmud.CompoundDoubtAndProspectivePermission
open Catalog

def words : List String := ["ורבי", "יוסי", "בחד", "ספקא", "מטהר", "בספק", "ספקא", "מיבעיא", "מהו", "דתימא", "הני", "מילי", "דיעבד", "אבל", "לכתחלה", "לא", "קא", "משמע", "לן"]

abbrev limited (alreadyTouched : Bool) := alreadyTouched
abbrev taught (alreadyTouched : Bool) := alreadyTouched || !alreadyTouched

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 2 = ["ורבי", "יוסי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 8 = ["ורבי", "יוסי", "בחד", "ספקא", "מטהר", "בספק", "ספקא", "מיבעיא"] ∧
     (words.drop 10).take 3 = ["הני", "מילי", "דיעבד"]) ∧
    (limited t = taught t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 13).take 6 = ["אבל", "לכתחלה", "לא", "קא", "משמע", "לן"]) ∧
    (limited false = false ∧ taught false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CompoundDoubtAndProspectivePermission
