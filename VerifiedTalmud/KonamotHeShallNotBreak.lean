import VerifiedTalmud.Catalog
/-! 20b:7. The flag says whether he benefited. “He shall not break his word.” -/
namespace Talmud.KonamotHeShallNotBreak
open Catalog

def words : List String := ["קונמות", "עובר", "(במדבר", "ל,", "ג)", "בלא", "יחל", "דברו"]

abbrev violates3456 (benefited : Bool) : Bool := benefited

theorem textualCase  :
    ((words.drop 0).take 2 = ["קונמות", "עובר"]) ∧
    (violates3456 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["בלא", "יחל", "דברו"]) ∧
    (violates3456 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KonamotHeShallNotBreak
