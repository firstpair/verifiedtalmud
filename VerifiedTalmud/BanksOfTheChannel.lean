import VerifiedTalmud.Catalog
/-! 87a:16–17. The flag says whether the measure refers to the banks. The banks, regarding an exchange. -/
namespace Talmud.BanksOfTheChannel
open Catalog

def paragraph16 : List String := ["לימא", "כתנאי", "אמרה", "לשמעתיה"]
def paragraph17 : List String := ["אלא", "באגפיה", "ולהחליף"]

def words : List String := paragraph16 ++ paragraph17
abbrev measured2670 (banks : Bool) : Bool := banks

theorem textualCase  :
    ((words.drop 0).take 4 = ["לימא", "כתנאי", "אמרה", "לשמעתיה"]) ∧
    (measured2670 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["אלא", "באגפיה", "ולהחליף"]) ∧
    (measured2670 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BanksOfTheChannel
