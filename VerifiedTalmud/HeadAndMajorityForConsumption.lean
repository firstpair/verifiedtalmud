import VerifiedTalmud.Catalog
/-! 7a:21. Rabbi Shimon’s criterion extends to consumption. Measure the body in equal units and interpret majority strictly. The two requirements are conjunctive. A mismatch of the head defeats this test independently. -/
namespace Talmud.HeadAndMajorityForConsumption
open Catalog

def words : List String := ["שמע", "מינה", "לאכילה", "נמי", "בעי", "רבי", "שמעון", "ראשו", "ורובו", "שמע", "מינה:"]

abbrev resembles168 (head : Bool) (matching total : Nat) := head = true ∧ total < 2 * matching

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 7 = ["לאכילה", "נמי", "בעי", "רבי", "שמעון", "ראשו", "ורובו"]) ∧
    (¬ resembles168 true n (2*n)) := by
  refine ⟨by decide, ?_⟩
  simp [resembles168]

theorem consequence (n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 4 = ["ראשו", "ורובו", "שמע", "מינה:"]) ∧
    (¬ resembles168 false n n) := by
  refine ⟨by decide, ?_⟩
  simp [resembles168]

end Talmud.HeadAndMajorityForConsumption
