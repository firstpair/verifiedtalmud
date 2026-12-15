import VerifiedTalmud.Catalog
/-! 8b:13. The decree: whoever ordains is killed and whoever is ordained is killed; the flags mark ordaining and being ordained. The city in which they ordain is destroyed and the boundary in which they ordain is uprooted; the flags mark ordination in a city and within its boundary. -/
namespace Talmud.KingdomDecreeOnOrdainers
open Catalog

def words : List String := ["אלא", "בטלו", "דיני", "קנסות", "מישראל", "שגזרה", "מלכות", "הרשעה", "גזרה", "כל", "הסומך", "יהרג", "וכל", "הנסמך", "יהרג", "ועיר", "שסומכין", "בה", "תחרב", "ותחום", "שסומכין", "בו", "יעקר"]

abbrev killed (ordains ordained : Bool) : Bool := ordains || ordained
abbrev ruined (city boundary : Bool) : Bool := city || boundary

theorem textualCase (o : Bool) :
    ((words.drop 9).take 3 = ["כל", "הסומך", "יהרג"]) ∧
    (killed true o = true ∧ killed false true = true ∧ killed false false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (b : Bool) :
    ((words.drop 15).take 4 = ["ועיר", "שסומכין", "בה", "תחרב"]) ∧
    (ruined true b = true ∧ ruined false true = true ∧ ruined false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.KingdomDecreeOnOrdainers
