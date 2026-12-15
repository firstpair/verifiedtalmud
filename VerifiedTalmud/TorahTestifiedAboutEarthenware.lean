import VerifiedTalmud.Catalog
/-! 24b:14. The Gemara asks for the source, and Rabbi Yonatan answers. Which Rabbi Yonatan is meant is not settled here; the catalog entry rabbi-yonatan is used (it currently merges the Tanna and the Amora). The first flag marks earthenware, the second contact by airspace. The Torah testified that an earthenware vessel imparts impurity from its airspace. -/
namespace Talmud.TorahTestifiedAboutEarthenware
open Catalog

def words : List String := ["והתם", "מנלן", "אמר", "רבי", "יונתן", "התורה", "העידה", "על", "כלי", "חרס"]

abbrev impureByAirspace (earthenware p : Bool) : Bool := earthenware && p
abbrev source (q : Person) : String := if q = «rabbi-yonatan» then "the Torah testified" else "unknown"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((words.drop 3).take 2 = ["רבי", "יונתן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     (words.drop 0).take 5 = ["והתם", "מנלן", "אמר", "רבי", "יונתן"]) ∧
    (impureByAirspace true a = a ∧ impureByAirspace false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yonatan» = true ∧
     (words.drop 5).take 5 = ["התורה", "העידה", "על", "כלי", "חרס"]) ∧
    (source «rabbi-yonatan» = "the Torah testified") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TorahTestifiedAboutEarthenware
