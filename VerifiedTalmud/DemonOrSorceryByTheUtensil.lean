import VerifiedTalmud.Catalog
/-! 67b:11. The first flag says he is particular about a certain utensil, the second that he performed magic. Abaye says one who is particular about the utensil works by a demon. One who is not particular about the utensil works by sorcery. -/
namespace Talmud.DemonOrSorceryByTheUtensil
open Catalog

def words : List String := ["אמר", "אביי", "דקפיד", "אמנא", "שד", "דלא", "קפיד", "אמנא", "כשפים"]

abbrev demonic (particular performedMagic : Bool) : Bool := performedMagic && particular
abbrev sorcery (particular performedMagic : Bool) : Bool := performedMagic && !particular

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 3 = ["דקפיד", "אמנא", "שד"]) ∧
    (demonic true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 5).take 4 = ["דלא", "קפיד", "אמנא", "כשפים"]) ∧
    (sorcery false m = m ∧ sorcery true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.DemonOrSorceryByTheUtensil
