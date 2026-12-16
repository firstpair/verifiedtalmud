import VerifiedTalmud.Catalog
/-! 32b:1. Rabban Shimon ben Gamliel lists consecrated things, terumot and tithes at the end of 32a. Codes zero through two stand for that list. This continuation extends all three to laypeople. Every listed example refutes that proposed restriction. The passage concerns responsibility, without asserting equal expertise. -/
namespace Talmud.EntrustedToOrdinaryPeople
open Catalog

def words : List String := ["ונמסרו", "לעמי", "הארץ"]

abbrev core839 (topic : Nat) := topic < 3
abbrev entrusted839 (topic : Nat) (_expert : Bool) := topic = 0 ∨ topic = 1 ∨ topic = 2

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 1 = ["ונמסרו"]) else
  false

theorem textualCase (i : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 3 = ["ונמסרו", "לעמי", "הארץ"]) ∧
    (core839 i → entrusted839 i false) := by
  refine ⟨by decide, ?_⟩
  unfold core839 entrusted839
  omega

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 3 = ["ונמסרו", "לעמי", "הארץ"]) ∧
    (¬ (∀ i, core839 i → ¬ entrusted839 i false)) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact h 0 (by decide) (by decide)

end Talmud.EntrustedToOrdinaryPeople
