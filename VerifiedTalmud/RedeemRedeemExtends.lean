import VerifiedTalmud.Catalog
/-! 12a:3–4. Extends. Asked. -/
namespace Talmud.RedeemRedeemExtends
open Catalog

def paragraph3 : List String := ["אי", "מה", "להלן", "זכר", "תמים", "ובן", "שנה", "אף", "כאן", "זכר", "תמים", "ובן", "שנה", "ת\"ל", "תפדה", "תפדה", "ריבה"]
def paragraph4 : List String := ["אי", "תפדה", "תפדה", "ריבה", "אפי'", "כל", "הני", "נמי", "א\"כ", "שה", "שה", "מאי", "אהני", "ליה"]

def words : List String := paragraph3 ++ paragraph4
abbrev extends4044 : Bool := true

theorem textualCase  :
    ((words.drop 13).take 4 = ["ת\"ל", "תפדה", "תפדה", "ריבה"]) ∧
    (extends4044 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 6 = ["א\"כ", "שה", "שה", "מאי", "אהני", "ליה"]) ∧
    (extends4044 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RedeemRedeemExtends
