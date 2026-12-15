import VerifiedTalmud.Catalog
/-! 102a:13–14. Restrict the model to domestic animals, wild animals and birds, and to this specific prohibition. Domestic means livestock here. The aligned explanation extends the plural to kosher birds and wild animals. -/
namespace Talmud.SingularAndPluralInTheLivingLimbBaraita
open Catalog

def paragraph13 : List String := ["תניא", "נמי", "הכי", "אבר", "מן", "החי", "בן", "נח", "מוזהר", "עליו", "על", "הטמאים", "כטהורים", "וישראל", "אינו", "מוזהר", "אלא", "על", "הטהורין", "בלבד"]
def paragraph14 : List String := ["איכא", "דאמרי", "טהורה", "ור\"מ", "איכא", "דאמרי", "טהורים", "ורבנן"]

def words : List String := paragraph13 ++ paragraph14
abbrev singularTeacher := «rabbi-meir»
abbrev applies (noahide kosher domestic plural : Bool) := noahide || (kosher && (domestic || plural))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 23).take 1 = ["ור\"מ"]) else
  false

theorem textualCase (k d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 7 = ["בן", "נח", "מוזהר", "עליו", "על", "הטמאים", "כטהורים"] ∧
     (words.drop 13).take 7 = ["וישראל", "אינו", "מוזהר", "אלא", "על", "הטהורין", "בלבד"]) ∧
    (applies true k d true ≠ applies false k d true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases d <;> decide

theorem consequence (k d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 8 = ["איכא", "דאמרי", "טהורה", "ור\"מ", "איכא", "דאמרי", "טהורים", "ורבנן"]) ∧
    (singularTeacher = «rabbi-meir» ∧ (applies false k d false ≠ applies false k d true ↔ k = true ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases d <;> decide

end Talmud.SingularAndPluralInTheLivingLimbBaraita
