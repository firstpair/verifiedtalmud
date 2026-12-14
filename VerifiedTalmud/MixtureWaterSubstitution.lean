import VerifiedTalmud.Catalog
/-! 77b:10. Hold the appearance in an equivalent amount of water fixed. The two differently colored media agree even if their actual appearances differ. Vary only the actual appearance and hold the hypothetical water test fixed. The classification changes precisely for water. -/
namespace Talmud.MixtureWaterSubstitution
open Catalog

def words : List String := ["מתני׳", "דם", "שנתערב", "במים", "אם", "יש", "בו", "מראית", "דם", "כשר", "נתערב", "ביין", "רואין", "אותו", "כאילו", "הוא", "מים", "נתערב", "בדם", "בהמה", "או", "בדם", "החיה", "רואין", "אותו", "כאילו", "הוא", "מים"]

inductive Medium where
 | water | wine | otherBlood
 deriving DecidableEq
def assess : Medium → Bool → Bool → Bool
 | .water, actual, _ => actual
 | .wine, _, waterTest => waterTest
 | .otherBlood, _, waterTest => waterTest

theorem textualCase (a b t : Bool) :
    ((words.drop 10).take 7 = ["נתערב", "ביין", "רואין", "אותו", "כאילו", "הוא", "מים"] ∧
     (words.drop 17).take 11 = ["נתערב", "בדם", "בהמה", "או", "בדם", "החיה", "רואין", "אותו", "כאילו", "הוא", "מים"]) ∧
    (assess .wine a t = assess .otherBlood b t) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (m : Medium) (t : Bool) :
    ((words.drop 1).take 9 = ["דם", "שנתערב", "במים", "אם", "יש", "בו", "מראית", "דם", "כשר"]) ∧
    (assess m true t ≠ assess m false t ↔ m = .water) := by
  refine ⟨by decide, ?_⟩
  cases m <;> simp [assess]

end Talmud.MixtureWaterSubstitution
