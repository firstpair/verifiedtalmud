import VerifiedTalmud.Catalog
/-! 68a:8–9. A non-virgin married to a High Priest. The flag says whether the commandment applies equally to all. It does not apply equally to all. -/
namespace Talmud.PositiveCommandmentNotEqualForAll
open Catalog

def paragraph8 : List String := ["אלא", "אי", "טעמא", "דנפשיה", "קאמר", "ואפי'", "חייבי", "עשה", "במאי", "מוקים", "לה"]
def paragraph9 : List String := ["בבעולה", "לכ\"ג", "ומאי", "שנא", "משום", "דהוי", "ליה", "עשה", "שאין", "שוה", "בכל"]

def words : List String := paragraph8 ++ paragraph9
abbrev distinct2322 (equalForAll : Bool) := !equalForAll

theorem textualCase  :
    ((words.drop 11).take 2 = ["בבעולה", "לכ\"ג"]) ∧
    (distinct2322 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 7 = ["משום", "דהוי", "ליה", "עשה", "שאין", "שוה", "בכל"]) ∧
    (distinct2322 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PositiveCommandmentNotEqualForAll
