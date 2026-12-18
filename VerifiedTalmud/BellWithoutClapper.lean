import VerifiedTalmud.Catalog
/-! 59a:1–2. The flag says whether it has a use. To give a child water. -/
namespace Talmud.BellWithoutClapper
open Catalog

def paragraph1 : List String := ["הואיל", "וראוי", "להקישו", "על", "גבי", "חרס"]
def paragraph2 : List String := ["איתמר", "נמי", "אמר", "ר'", "יוסי", "בר'", "חנינא", "הואיל", "וראוי", "להקישו", "על", "גבי", "חרס", "ר'", "יוחנן", "אמר", "הואיל", "וראוי", "לגמע", "בו", "מים", "לתינוק"]

def words : List String := paragraph1 ++ paragraph2
abbrev vessel3228 (strikeOrWater : Bool) : Bool := strikeOrWater

theorem textualCase  :
    ((words.drop 0).take 6 = ["הואיל", "וראוי", "להקישו", "על", "גבי", "חרס"]) ∧
    (vessel3228 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 9 = ["ר'", "יוחנן", "אמר", "הואיל", "וראוי", "לגמע", "בו", "מים", "לתינוק"]) ∧
    (vessel3228 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BellWithoutClapper
