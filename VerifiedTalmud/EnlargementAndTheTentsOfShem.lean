import VerifiedTalmud.Catalog
/-! 10a:1. The interpretation distinguishes the blessing to Japheth from the condition for the Divine Presence. Hold the blessing fixed. Outside the tents the condition excludes the Presence. The phrase only in supplies a necessary condition. For a place within the tents the restriction alone is consistent with either outcome. -/
namespace Talmud.EnlargementAndTheTentsOfShem
open Catalog

def words : List String := ["אף", "על", "גב", "דיפת", "אלהים", "ליפת", "אין", "השכינה", "שורה", "אלא", "באהלי", "שם"]

abbrev permitted959 (inShem rests : Bool) := rests = true → inShem = true

def inPassage (p : Person) : Bool :=
  if p = «yefet» then decide ((words.drop 5).take 1 = ["ליפת"]) else
  if p = «shem» then decide ((words.drop 11).take 1 = ["שם"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «yefet» = true ∧
     inPassage «shem» = true ∧
     (words.drop 0).take 6 = ["אף", "על", "גב", "דיפת", "אלהים", "ליפת"] ∧
     (words.drop 6).take 6 = ["אין", "השכינה", "שורה", "אלא", "באהלי", "שם"]) ∧
    (permitted959 false r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «yefet» = true ∧
     inPassage «shem» = true ∧
     (words.drop 6).take 6 = ["אין", "השכינה", "שורה", "אלא", "באהלי", "שם"]) ∧
    (permitted959 true true ∧ permitted959 true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EnlargementAndTheTentsOfShem
