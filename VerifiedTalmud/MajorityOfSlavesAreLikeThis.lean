import VerifiedTalmud.Catalog
/-! 93a:1–2. The first flag marks a defect found in most slaves, the second a defect found in all. If most slaves are so, the sale stands. The reason is that all slaves are so; the sale stands for that reason, and no proof follows about following the majority. -/
namespace Talmud.MajorityOfSlavesAreLikeThis
open Catalog

def paragraph1 : List String := ["מאי", "טעמא", "לאו", "משום", "דרובא", "הכי", "איתנהו"]
def paragraph2 : List String := ["לא", "כולהו", "הכי", "איתנהו"]

def words : List String := paragraph1 ++ paragraph2
abbrev mistakenSale (defectCommon allHave : Bool) : Bool := !defectCommon && !allHave

theorem textualCase (a : Bool) :
    ((words.drop 2).take 5 = ["לאו", "משום", "דרובא", "הכי", "איתנהו"]) ∧
    (mistakenSale true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (m : Bool) :
    ((words.drop 7).take 4 = ["לא", "כולהו", "הכי", "איתנהו"]) ∧
    (mistakenSale m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MajorityOfSlavesAreLikeThis
