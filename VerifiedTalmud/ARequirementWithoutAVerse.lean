import VerifiedTalmud.Catalog
/-! 19a:11. The aligned explanation identifies Reish Lakish interpreting Rabbi Yishmael. The hypothetical requirement of initial knowledge might still rest on tradition. In this two-source model the reported conclusion excludes the surviving alternative as a basis for requiring knowledge at the outset. -/
namespace Talmud.ARequirementWithoutAVerse
open Catalog

def words : List String := ["איצטריך", "סלקא", "דעתך", "אמינא", "מקרא", "לית", "ליה", "מגמרא", "אית", "ליה", "קמ\"ל:"]

abbrev basis630 (verse tradition : Bool) := verse || tradition

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 1 = ["איצטריך"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 5).take 2 = ["לית", "ליה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 6 = ["מקרא", "לית", "ליה", "מגמרא", "אית", "ליה"]) ∧
    (basis630 false t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 10).take 1 = ["קמ\"ל:"]) ∧
    (basis630 false true ≠ basis630 false false ∧ basis630 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ARequirementWithoutAVerse
