import VerifiedTalmud.Catalog
/-! 33a:7. Normalize the principal to twice the unit so half damages remain integral. The five measures are full, half, double, fourfold and fivefold, in textual order. The concluding liability concerns witnesses falsely denying knowledge. This difference measures the underlying claims, not a payment assessed against the witnesses. -/
namespace Talmud.WitnessesAndTheFivePaymentMeasures
open Catalog

def words : List String := ["משביע", "אני", "עליכם", "אם", "לא", "תבואו", "ותעידוני", "שיש", "לי", "ביד", "פלוני", "נזק", "וחצי", "נזק", "תשלומי", "כפל", "ותשלומי", "ארבעה", "וחמשה", "ושאנס", "איש", "פלוני", "את", "בתי", "ופתה", "את", "בתי", "ושהכני", "בני", "ושחבל", "בי", "חבירי", "ושהדליק", "את", "גדישי", "ביוה\"כ", "הרי", "אלו", "חייבין:"]

abbrev measures1227 (unit : Nat) := [2*unit,unit,4*unit,8*unit,10*unit]
abbrev uplift1227 (unit : Nat) := (10*unit)-(8*unit)

theorem textualCase (n : Nat) :
    ((words.drop 11).take 8 = ["נזק", "וחצי", "נזק", "תשלומי", "כפל", "ותשלומי", "ארבעה", "וחמשה"]) ∧
    (measures1227 n = [2*n,n,2*(2*n),4*(2*n),5*(2*n)]) := by
  refine ⟨by decide, ?_⟩
  simp [measures1227] <;> omega

theorem consequence (n : Nat) :
    ((words.drop 16).take 3 = ["ותשלומי", "ארבעה", "וחמשה"] ∧
     (words.drop 36).take 3 = ["הרי", "אלו", "חייבין:"]) ∧
    (uplift1227 n = 2*n) := by
  refine ⟨by decide, ?_⟩
  unfold uplift1227
  omega

end Talmud.WitnessesAndTheFivePaymentMeasures
