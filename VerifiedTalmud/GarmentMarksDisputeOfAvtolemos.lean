import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 87b:17. He is liable only in a matter that is in dispute, and only when he rules against the court. The flags mark the two conditions. One side is Rabbi Yonatan ben Avtolemos and the other is the Rabbis, who are not a catalog person. The Hebrew prints the first name in parentheses. -/
namespace Talmud.GarmentMarksDisputeOfAvtolemos
open Catalog

def words : List String := ["נגעי", "בגדים", "בפלוגתא", "דר'", "(יונתן)", "בן", "אבטולמוס", "ורבנן", "דתניא", "ר'", "(יונתן)", "בן", "אבטולמוס", "אומר", "מנין"]

abbrev elderLiable (disputedMatter rulesAgainstCourt : Bool) := disputedMatter && rulesAgainstCourt
abbrev namedSide (p : Person) : Nat := if p = «rabbi-yonatan-b-avtolemos» then 1 else 0
abbrev parties : Nat := namedSide «rabbi-yonatan-b-avtolemos» + 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan-b-avtolemos» then decide ((words.drop 5).take 3 = ["בן", "אבטולמוס", "ורבנן"]) else
  false

theorem textualCase (d r : Bool) :
    (inPassage «rabbi-yonatan-b-avtolemos» = true ∧
     (words.drop 0).take 3 = ["נגעי", "בגדים", "בפלוגתא"]) ∧
    (elderLiable d r = true ↔ d = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yonatan-b-avtolemos» = true ∧
     (words.drop 8).take 6 = ["דתניא", "ר'", "(יונתן)", "בן", "אבטולמוס", "אומר"]) ∧
    (namedSide «rabbi-yonatan-b-avtolemos» = 1 ∧ parties = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GarmentMarksDisputeOfAvtolemos
