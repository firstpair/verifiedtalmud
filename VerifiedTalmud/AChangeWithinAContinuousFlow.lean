import VerifiedTalmud.Catalog
/-! 63b:1. Ulla son of Rav Ilai is introduced at the end of 63a. The flags indicate ritual impurity at successive observations within the same flow. The example depends on a change of classification even without a physical interruption. -/
namespace Talmud.AChangeWithinAContinuousFlow
open Catalog

def words : List String := ["בשופעת", "דם", "טמא", "מתוך", "דם", "טהור"]

abbrev transition766 (earlier later : Bool) := !earlier && later

def inPassage (p : Person) : Bool :=
  if p = «rav-ulla-b-rav-ilai» then decide ((words.drop 0).take 6 = ["בשופעת", "דם", "טמא", "מתוך", "דם", "טהור"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-ulla-b-rav-ilai» = true ∧
     (words.drop 0).take 6 = ["בשופעת", "דם", "טמא", "מתוך", "דם", "טהור"]) ∧
    (transition766 a b = true ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-ulla-b-rav-ilai» = true ∧
     (words.drop 1).take 5 = ["דם", "טמא", "מתוך", "דם", "טהור"]) ∧
    (transition766 b b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AChangeWithinAContinuousFlow
