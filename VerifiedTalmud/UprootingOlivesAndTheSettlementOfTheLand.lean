import VerifiedTalmud.Catalog
/-! 101a:7. The first flag says he demands to uproot them, the second that the settlement of the Land of Israel is at stake. The court does not listen to him. Rabbi Yoḥanan says it is for the settlement of the Land of Israel; Rabbi Yirmeya remarks that such a ruling needs a great Sage. Without that concern, his demand would decide. -/
namespace Talmud.UprootingOlivesAndTheSettlementOfTheLand
open Catalog

def words : List String := ["תנא", "אמר", "הלה", "זיתיי", "אני", "נוטל", "אין", "שומעין", "לו", "מאי", "טעמא", "אמר", "רבי", "יוחנן", "משום", "ישוב", "ארץ", "ישראל", "אמר", "ר'", "ירמיה", "כגון", "דא", "צריכא", "רבה"]

abbrev mayUproot (ownerDemands settlementConcern : Bool) : Bool := ownerDemands && !settlementConcern

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 19).take 2 = ["ר'", "ירמיה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 1).take 8 = ["אמר", "הלה", "זיתיי", "אני", "נוטל", "אין", "שומעין", "לו"]) ∧
    (mayUproot d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 14).take 4 = ["משום", "ישוב", "ארץ", "ישראל"]) ∧
    (mayUproot d false = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.UprootingOlivesAndTheSettlementOfTheLand
