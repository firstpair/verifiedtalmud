import VerifiedTalmud.Catalog
/-! 53b:24. The full Mishnah at 51b:19 has only one cup after the meal. Beit Shammai puts wine first and Beit Hillel puts Grace first. Both orders contain both blessings. Switching schools reverses their order. -/
namespace Talmud.OneCupOrderRecalled
open Catalog

def words : List String := ["בא", "להם", "יין", "וכו':"]

def context51bp19 : List String := ["בא", "להן", "יין", "אחר", "המזון", "אם", "אין", "שם", "אלא", "אותו", "כוס", "בית", "שמאי", "אומרים", "מברך", "על", "היין", "ואח\"כ", "מברך", "על", "המזון", "ובית", "הלל", "אומרים", "מברך", "על", "המזון", "ואח\"כ", "מברך", "על", "היין"]
inductive Blessing where
  | wine | grace
  deriving DecidableEq
def order (shammai : Bool) : List Blessing :=
  if shammai then [.wine,.grace] else [.grace,.wine]

theorem textualCase  :
    ((words.drop 0).take 3 = ["בא", "להם", "יין"]) ∧
    ((context51bp19.drop 11).take 20 = ["בית", "שמאי", "אומרים", "מברך", "על", "היין", "ואח\"כ", "מברך", "על", "המזון", "ובית", "הלל", "אומרים", "מברך", "על", "המזון", "ואח\"כ", "מברך", "על", "היין"] ∧ (order true = [.wine,.grace] ∧ order false = [.grace,.wine])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (shammai : Bool) :
    ((words.drop 0).take 4 = ["בא", "להם", "יין", "וכו':"]) ∧
    ((context51bp19.drop 11).take 20 = ["בית", "שמאי", "אומרים", "מברך", "על", "היין", "ואח\"כ", "מברך", "על", "המזון", "ובית", "הלל", "אומרים", "מברך", "על", "המזון", "ואח\"כ", "מברך", "על", "היין"] ∧ (order (!shammai) = (order shammai).reverse)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases shammai <;> decide

end Talmud.OneCupOrderRecalled
