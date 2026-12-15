import VerifiedTalmud.Catalog
/-! 83b:1. Record the final unresolved marker across all four cases of land acquisition with trees. Any assignment is consistent with the absence of reported answers. This asserts no legal permission. -/
namespace Talmud.AshisFourTreeSeparators
open Catalog

def words : List String := ["בעי", "רב", "אשי", "בור", "מהו", "שתפסיק", "אמת", "המים", "מהו", "שתפסיק", "רשות", "הרבים", "מהו", "ריכבא", "דדיקלי", "מהו", "תיקו"]

inductive Barrier where | pit | stream | road | palms deriving DecidableEq
open Barrier
abbrev casesAsked := [pit,stream,road,palms]
abbrev recorded (_ : Barrier) : Option Bool := none
abbrev compatible (answer : Barrier → Bool) := ∀ b ∈ casesAsked, recorded b = none ∨ recorded b = some (answer b)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 14 = ["בור", "מהו", "שתפסיק", "אמת", "המים", "מהו", "שתפסיק", "רשות", "הרבים", "מהו", "ריכבא", "דדיקלי", "מהו", "תיקו"]) ∧
    (casesAsked.Nodup ∧ casesAsked.map recorded = [none,none,none,none]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (answer : Barrier → Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 3 = ["בעי", "רב", "אשי"] ∧
     (words.drop 16).take 1 = ["תיקו"]) ∧
    (compatible answer) := by
  refine ⟨by decide, ?_⟩
  intro b _
  exact Or.inl rfl

end Talmud.AshisFourTreeSeparators
