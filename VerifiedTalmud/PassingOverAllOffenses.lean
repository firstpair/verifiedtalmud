import VerifiedTalmud.Catalog
/-! 17a:14. In the saying attributed here to Rava, forbearance entails that all offenses are passed over. The model counts no outstanding offenses under that premise. The forward implication alone cannot establish a converse. Even a positive count could all be pardoned without satisfying its premise. -/
namespace Talmud.PassingOverAllOffenses
open Catalog

def words : List String := ["(רבא", "אמר)", "כל", "המעביר", "על", "מדותיו", "מעבירין", "לו", "על", "כל", "פשעיו", "שנאמר", "נושא", "עון", "ועובר", "על", "פשע", "למי", "נושא", "עון", "למי", "שעובר", "על", "פשע"]

def promise (forbearing : Bool) (total pardoned : Nat) := pardoned ≤ total ∧ (forbearing = true → pardoned = total)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["(רבא"]) else
  false

theorem textualCase (n p : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 9 = ["כל", "המעביר", "על", "מדותיו", "מעבירין", "לו", "על", "כל", "פשעיו"]) ∧
    (promise true n p → n - p = 0) := by
  refine ⟨by decide, ?_⟩
  simp [promise] <;> omega

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 17).take 7 = ["למי", "נושא", "עון", "למי", "שעובר", "על", "פשע"]) ∧
    (0 < n → promise false n n ∧ promise false n 0) := by
  refine ⟨by decide, ?_⟩
  simp [promise] <;> omega

end Talmud.PassingOverAllOffenses
