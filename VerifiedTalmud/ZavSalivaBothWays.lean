import VerifiedTalmud.Catalog
/-! 25b:1–2. Both. From saliva. -/
namespace Talmud.ZavSalivaBothWays
open Catalog

def paragraph1 : List String := ["זובו", "של", "זב", "ורוקו", "ושכבת", "זרעו", "ומימי", "רגליו", "ודם", "הנדה", "מטמאין", "בין", "במגע", "בין", "במשא"]
def paragraph2 : List String := ["ודלמא", "ה\"נ", "לפי", "שא\"א", "בלא", "צחצוחי", "זיבה", "א\"כ", "לתנייה", "גבי", "זובו", "מ\"ש", "דקתני", "לה", "גבי", "רוקו", "אלא", "משום", "דאתי", "מרוקו"]

def words : List String := paragraph1 ++ paragraph2
abbrev carried5201 : Bool := true

theorem textualCase  :
    ((words.drop 10).take 5 = ["מטמאין", "בין", "במגע", "בין", "במשא"]) ∧
    (carried5201 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 4 = ["אלא", "משום", "דאתי", "מרוקו"]) ∧
    (carried5201 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZavSalivaBothWays
