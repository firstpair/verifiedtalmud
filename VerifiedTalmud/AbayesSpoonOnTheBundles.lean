import VerifiedTalmud.Catalog
/-! 142b:17. Model Abaye’s extra precaution as a choice. The bundles are fit to lean on. For the comparison assume a spoon would be used for otherwise unusable bundles in either case. -/
namespace Talmud.AbayesSpoonOnTheBundles
open Catalog

def words : List String := ["אמר", "אביי", "אי", "לאו", "דאדם", "חשוב", "אנא", "כפא", "אכיפי", "למה", "לי", "הא", "חזו", "למיזגא", "עלייהו"]

abbrev usesSpoon (prominent usable : Bool) := prominent || !usable

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 9 = ["אי", "לאו", "דאדם", "חשוב", "אנא", "כפא", "אכיפי", "למה", "לי"] ∧
     (words.drop 11).take 4 = ["הא", "חזו", "למיזגא", "עלייהו"]) ∧
    (usesSpoon p true = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (u : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 7).take 8 = ["כפא", "אכיפי", "למה", "לי", "הא", "חזו", "למיזגא", "עלייהו"]) ∧
    (usesSpoon true u ≠ usesSpoon false u ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.AbayesSpoonOnTheBundles
