import VerifiedTalmud.Catalog
/-! 51a:8–9. Acquired from him. Also. -/
namespace Talmud.AcquiredFromHim
open Catalog

def paragraph8 : List String := ["הכא", "במאי", "עסקינן", "בשקנו", "מידו"]
def paragraph9 : List String := ["אי", "הכי", "בנות", "נמי", "בשקנו", "לזו", "ולא", "קנו", "לזו"]

def words : List String := paragraph8 ++ paragraph9
abbrev acquired4772 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["הכא", "במאי", "עסקינן", "בשקנו", "מידו"]) ∧
    (acquired4772 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["אי", "הכי", "בנות", "נמי"]) ∧
    (acquired4772 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AcquiredFromHim
