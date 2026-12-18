import VerifiedTalmud.Catalog
/-! 15a:1–2. The flags say whether free and in the covenant. Each has a different reason. -/
namespace Talmud.FreeMenAndCovenantMembers
open Catalog

def paragraph1 : List String := ["בני", "חורין", "ובני", "ברית", "בני", "חורין", "למעוטי", "עבדים", "בני", "ברית", "למעוטי", "עובדי", "כוכבים"]
def paragraph2 : List String := ["וצריכא", "דאי", "אשמעינן", "עבד", "משום", "דאין", "לו", "יחס", "אבל", "נכרי", "דיש", "לו", "יחס", "אימא", "לא", "ואי", "אשמעינן", "נכרי", "משום", "דלא", "שייך", "במצות", "אבל", "עבד", "דשייך", "במצות", "אימא", "לא", "צריכא"]

def words : List String := paragraph1 ++ paragraph2
abbrev valid3167 (free covenant : Bool) : Bool := free && covenant

theorem textualCase  :
    ((words.drop 4).take 9 = ["בני", "חורין", "למעוטי", "עבדים", "בני", "ברית", "למעוטי", "עובדי", "כוכבים"]) ∧
    (valid3167 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 8 = ["וצריכא", "דאי", "אשמעינן", "עבד", "משום", "דאין", "לו", "יחס"]) ∧
    (valid3167 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FreeMenAndCovenantMembers
