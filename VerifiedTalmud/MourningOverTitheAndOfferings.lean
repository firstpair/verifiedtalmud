import VerifiedTalmud.Catalog
/-! 101a:11. The flags mark second tithe and an offering of all generations. The mourner’s declaration forbids him the lenient second tithe. By a fortiori from the lenient tithe, offerings of all generations are surely forbidden to him; only a case that is neither is permitted. -/
namespace Talmud.MourningOverTitheAndOfferings
open Catalog

def words : List String := ["דאי", "בקדשי", "דורות", "ק\"ו", "ממעשר", "הקל", "ומה", "מעשר", "הקל", "אמרה", "תורה", "(דברים", "כו,", "יד)", "לא", "אכלתי", "באוני", "ממנו", "בקדשי", "דורות", "לא", "כל", "שכן"]

abbrev forbiddenToOnen (secondTithe sacrificeForAllGenerations : Bool) : Bool := secondTithe || sacrificeForAllGenerations

theorem textualCase (g : Bool) :
    ((words.drop 14).take 4 = ["לא", "אכלתי", "באוני", "ממנו"]) ∧
    (forbiddenToOnen true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (t : Bool) :
    ((words.drop 18).take 5 = ["בקדשי", "דורות", "לא", "כל", "שכן"]) ∧
    (forbiddenToOnen t true = true ∧ forbiddenToOnen false false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.MourningOverTitheAndOfferings
