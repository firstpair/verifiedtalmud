import VerifiedTalmud.Catalog
/-! 4b:4–5. His or hers. The rest. -/
namespace Talmud.HisMourningOrHers
open Catalog

def paragraph4 : List String := ["לא", "קשיא", "כאן", "באבילות", "דידיה", "כאן", "באבילות", "דידה"]
def paragraph5 : List String := ["והא", "אביו", "של", "חתן", "או", "אמה", "של", "כלה", "קתני", "כי", "קתני", "אשארא"]

def words : List String := paragraph4 ++ paragraph5
abbrev resolved5105 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 6 = ["כאן", "באבילות", "דידיה", "כאן", "באבילות", "דידה"]) ∧
    (resolved5105 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 3 = ["כי", "קתני", "אשארא"]) ∧
    (resolved5105 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HisMourningOrHers
