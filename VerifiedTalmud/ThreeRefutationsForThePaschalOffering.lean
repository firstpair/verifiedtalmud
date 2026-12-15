import VerifiedTalmud.Catalog
/-! 48b:19–21. The burnt offering is refuted as wholly burnt, the sin offering as atoning for karet, the guilt offering as most holy: three refutations. All of them share being offerings of the most sacred order, which the Paschal offering is not. The flag marks the most sacred order. -/
namespace Talmud.ThreeRefutationsForThePaschalOffering
open Catalog

def paragraph19 : List String := ["מה", "לעולה", "שכן", "כליל"]
def paragraph20 : List String := ["מחטאת", "מה", "לחטאת", "שכן", "מכפרת", "על", "חייבי", "כריתות"]
def paragraph21 : List String := ["מאשם", "מה", "לאשם", "שכן", "קדשי", "קדשים", "מכולן", "נמי", "שכן", "קדשי", "קדשים"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev refutations : List String := ["burnt offering: wholly burnt","sin offering: atones for karet","guilt offering: most holy"]
abbrev derivable (mostHoly : Bool) : Bool := !mostHoly

theorem textualCase  :
    ((words.drop 0).take 4 = ["מה", "לעולה", "שכן", "כליל"]) ∧
    (refutations.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    ((words.drop 18).take 5 = ["מכולן", "נמי", "שכן", "קדשי", "קדשים"]) ∧
    (derivable true = false ∧ derivable m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ThreeRefutationsForThePaschalOffering
