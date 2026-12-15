import VerifiedTalmud.Catalog
/-! 48b:1. Use the aligned account of the shirt opening. A seal and an integral part of the fabric are different properties. Both examples are closed before opening. They provide a counterexample to classification by that fact alone. -/
namespace Talmud.BarrelStopperAndShirtOpening
open Catalog

def words : List String := ["מה", "בין", "זו", "למגופת", "חבית", "א\"ל", "רבא", "זה", "חיבור", "וזה", "אינו", "חיבור"]

inductive Closure where | weave | stopper deriving DecidableEq
abbrev integral (x : Closure) := x == .weave
abbrev sealed (_x : Closure) := true

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 2 = ["א\"ל", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["מה", "בין", "זו", "למגופת", "חבית"] ∧
     (words.drop 7).take 5 = ["זה", "חיבור", "וזה", "אינו", "חיבור"]) ∧
    (integral .weave = true ∧ integral .stopper = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 7).take 5 = ["זה", "חיבור", "וזה", "אינו", "חיבור"]) ∧
    (sealed .weave = sealed .stopper ∧ integral .weave ≠ integral .stopper) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BarrelStopperAndShirtOpening
