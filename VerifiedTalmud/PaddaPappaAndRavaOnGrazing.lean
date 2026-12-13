import VerifiedTalmud.Catalog
/-! 17b:13. Of the three named readings, removing Bar Padda from those who read the passage as grazing leaves precisely Rav Pappa. Both treat that reading as common ground. In this trio Rava alone falls outside the grazing pair. He reads the passage as referring to offering the animal. -/
namespace Talmud.PaddaPappaAndRavaOnGrazing
open Catalog

def words : List String := ["בר", "פדא", "אמר", "לרעיה", "ואליבא", "דדברי", "הכל", "(דאתמר)", "רבא", "אמר", "ליקרב", "ואליבא", "דר\"א", "רב", "פפא", "אמר", "לרעיה", "ואליבא", "דדברי", "הכל"]

def graze (p : Person) := p = «bar-padda» ∨ p = «rav-pappa»
def trio (p : Person) := graze p ∨ p = «rava»

def inPassage (p : Person) : Bool :=
  if p = «bar-padda» then decide ((words.drop 0).take 2 = ["בר", "פדא"]) else
  if p = «rav-pappa» then decide ((words.drop 13).take 2 = ["רב", "פפא"]) else
  if p = «rava» then decide ((words.drop 8).take 1 = ["רבא"]) else
  false

theorem textualCase (p : Person) :
    (inPassage «bar-padda» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 7 = ["בר", "פדא", "אמר", "לרעיה", "ואליבא", "דדברי", "הכל"] ∧
     (words.drop 13).take 7 = ["רב", "פפא", "אמר", "לרעיה", "ואליבא", "דדברי", "הכל"]) ∧
    ((graze p ∧ p ≠ «bar-padda») ↔ p = «rav-pappa») := by
  refine ⟨by decide, ?_⟩
  unfold graze
  have h : «rav-pappa» ≠ «bar-padda» := by decide
  grind

theorem consequence (p : Person) :
    (inPassage «bar-padda» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 5 = ["רבא", "אמר", "ליקרב", "ואליבא", "דר\"א"]) ∧
    ((trio p ∧ ¬ graze p) ↔ p = «rava») := by
  refine ⟨by decide, ?_⟩
  have h : ¬ graze «rava» := by unfold graze; decide
  unfold trio
  grind

end Talmud.PaddaPappaAndRavaOnGrazing
