import VerifiedTalmud.Catalog
/-! 63b:1. The question associates here you are with Natan. The pair records the wording and the authority together. The reply pairs deliver with Rabbi Yehuda HaNasi. Both the wording and attribution change. -/
namespace Talmud.TwoImperativesAndTwoAuthorities
open Catalog

def words : List String := ["מאי", "לאו", "בהילך", "ור'", "נתן", "לא", "בהולך", "ורבי"]

inductive Wording where | here | deliver deriving DecidableEq
abbrev reading (reply : Bool) := if reply then (Wording.deliver,«rabi») else (Wording.here,«rabbi-natan-habavli»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 3).take 2 = ["ור'", "נתן"]) else
  if p = «rabi» then decide ((words.drop 7).take 1 = ["ורבי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 5 = ["מאי", "לאו", "בהילך", "ור'", "נתן"]) ∧
    (reading false = (.here,«rabbi-natan-habavli»)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 5).take 3 = ["לא", "בהולך", "ורבי"]) ∧
    (reading true = (.deliver,«rabi») ∧ (reading true).1 ≠ (reading false).1 ∧ (reading true).2 ≠ (reading false).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoImperativesAndTwoAuthorities
