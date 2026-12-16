import VerifiedTalmud.Catalog
/-! 35b:13. For the Canaanites living outside the land the baraita makes repentance sufficient for acceptance. The continuation on 36a attributes this reading to Rabbi Shimon. Without either the location premise or the repentance premise, the stated implication alone is compatible with either outcome. -/
namespace Talmud.RepentanceAndTheGeographicQualification
open Catalog

def words : List String := ["כמאן", "אזלא", "הא", "דתניא", "(דברים", "כא,", "י)", "ושבית", "שביו", "לרבות", "כנענים", "שבחוצה", "לארץ", "שאם", "חוזרין", "בתשובה", "מקבלין", "אותן"]

abbrev teaching283 (outside repents accepted : Bool) := outside = true → repents = true → accepted = true

theorem textualCase (a : Bool) :
    ((words.drop 9).take 9 = ["לרבות", "כנענים", "שבחוצה", "לארץ", "שאם", "חוזרין", "בתשובה", "מקבלין", "אותן"]) ∧
    (teaching283 true true a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (r a o : Bool) :
    ((words.drop 13).take 5 = ["שאם", "חוזרין", "בתשובה", "מקבלין", "אותן"]) ∧
    (teaching283 false r a ∧ teaching283 o false a) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> cases o <;> decide

end Talmud.RepentanceAndTheGeographicQualification
