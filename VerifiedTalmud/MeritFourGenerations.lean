import VerifiedTalmud.Catalog
/-! 24a:1. Yes. Four generations. -/
namespace Talmud.MeritFourGenerations
open Catalog

def words : List String := ["זכתה", "וקדמה", "ארבעה", "דורות", "בישראל", "למלכו':"]

abbrev generations5365 : Nat := 4

theorem textualCase  :
    ((words.drop 0).take 2 = ["זכתה", "וקדמה"]) ∧
    (generations5365 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 4 = ["ארבעה", "דורות", "בישראל", "למלכו':"]) ∧
    (generations5365 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeritFourGenerations
