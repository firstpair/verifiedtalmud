import VerifiedTalmud.Catalog
/-! 30b:12. Beit Hillel reads the pronoun as restricting the prohibition to the original objects. The first exclusion removes offspring independently of change. Even the original item falls outside the stated prohibition once transformed. Other grounds are not considered. -/
namespace Talmud.HillelsSchoolOnOffspringAndChanges
open Catalog

def words : List String := ["ב\"ה", "סברי", "הם", "ולא", "ולדותיהן", "הם", "ולא", "שינוייהן"]

abbrev retained487 (offspring transformed : Bool) := !offspring && !transformed

theorem textualCase (t : Bool) :
    ((words.drop 0).take 5 = ["ב\"ה", "סברי", "הם", "ולא", "ולדותיהן"]) ∧
    (retained487 true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (o t : Bool) :
    ((words.drop 5).take 3 = ["הם", "ולא", "שינוייהן"]) ∧
    (retained487 o t = true ↔ o = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases t <;> decide

end Talmud.HillelsSchoolOnOffspringAndChanges
