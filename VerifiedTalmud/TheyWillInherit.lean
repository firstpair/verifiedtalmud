import VerifiedTalmud.Catalog
/-! 131a:10. Because of the wording. “They will inherit”, not “take”. -/
namespace Talmud.TheyWillInherit
open Catalog

def words : List String := ["א\"ל", "משום", "דקא", "מפיק", "לה", "בלשון", "ירתון"]

abbrev yohananBenBeroka2720 (wording : String) : Bool := wording == "inherit"

theorem textualCase  :
    ((words.drop 1).take 4 = ["משום", "דקא", "מפיק", "לה"]) ∧
    (yohananBenBeroka2720 "inherit" = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 2 = ["בלשון", "ירתון"]) ∧
    (yohananBenBeroka2720 "take" = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheyWillInherit
