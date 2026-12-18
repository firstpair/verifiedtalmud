import VerifiedTalmud.Catalog
/-! 75b:17. Readers: 0 the man Joshua; Psalms 78:25. “Man did eat the bread of the mighty”. -/
namespace Talmud.BreadOfTheMighty
open Catalog

def words : List String := ["דבר", "אחר", "לחם", "אבירים", "אכל", "איש"]

abbrev mightyAte2586 (who : Nat) : Bool := who == 0

theorem textualCase  :
    ((words.drop 0).take 2 = ["דבר", "אחר"]) ∧
    (mightyAte2586 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 4 = ["לחם", "אבירים", "אכל", "איש"]) ∧
    (mightyAte2586 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BreadOfTheMighty
