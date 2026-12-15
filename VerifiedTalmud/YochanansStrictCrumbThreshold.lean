import VerifiedTalmud.Catalog
/-! 52b:20. Use a common unit of volume. The permission cited from Yoḥanan concerns crumbs strictly below the measure. This proves downward closure of the numerical condition alone. -/
namespace Talmud.YochanansStrictCrumbThreshold
open Catalog

def words : List String := ["מסייע", "ליה", "לר'", "יוחנן", "דא\"ר", "יוחנן", "פירורין", "שאין", "בהם", "כזית", "מותר", "לאבדן", "ביד"]

abbrev underMeasure (crumb olive : Nat) := crumb < olive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["לר'", "יוחנן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 4 = ["פירורין", "שאין", "בהם", "כזית"]) ∧
    (¬ underMeasure n n ∧ underMeasure n (n+1)) := by
  refine ⟨by decide, ?_⟩
  unfold underMeasure; omega

theorem consequence (a b z : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 3 = ["מותר", "לאבדן", "ביד"]) ∧
    (a ≤ b → underMeasure b z → underMeasure a z) := by
  refine ⟨by decide, ?_⟩
  unfold underMeasure; omega

end Talmud.YochanansStrictCrumbThreshold
