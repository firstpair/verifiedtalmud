import VerifiedTalmud.Catalog
/-! 8a:12. Compare the Sages’ stated twenty-three with the smaller panel of three in the underlying dispute. In the aligned explanation both positions require the larger panel for an actual capital case. In the disputed lesser case compare the Sages’ rule with the three-judge view. -/
namespace Talmud.TheSagesPanelForTheDefamer
open Catalog

def words : List String := ["וחכמים", "אומרים", "מוציא", "שם", "רע", "בעשרים", "ושלשה:"]

abbrev panel1706 (larger : Bool) : Nat := if larger then 23 else 3

theorem textualCase (n : Nat) :
    ((words.drop 2).take 5 = ["מוציא", "שם", "רע", "בעשרים", "ושלשה:"]) ∧
    (3 + n = panel1706 true ↔ n = 20) := by
  refine ⟨by decide, ?_⟩
  change 3 + n = 23 ↔ n = 20; omega

theorem consequence (c : Bool) :
    ((words.drop 0).take 7 = ["וחכמים", "אומרים", "מוציא", "שם", "רע", "בעשרים", "ושלשה:"]) ∧
    (panel1706 true ≠ panel1706 c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheSagesPanelForTheDefamer
