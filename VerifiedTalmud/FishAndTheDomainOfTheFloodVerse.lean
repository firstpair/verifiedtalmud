import VerifiedTalmud.Catalog
/-! 108a:21. The dry-land qualifier restricts the scope of the assertion. The first inference tests only inclusion in that domain. Give a witness interpretation where all members of the dry-land class die and the sea class survives. The negative conclusion is compatible with the restricted universal. -/
namespace Talmud.FishAndTheDomainOfTheFloodVerse
open Catalog

def words : List String := ["(בראשית", "ז,", "כב)", "מכל", "אשר", "בחרבה", "מתו", "ולא", "דגים", "שבים"]

abbrev covered149 (dry : Bool) := dry = true

theorem textualCase (d : Bool) :
    ((words.drop 3).take 4 = ["מכל", "אשר", "בחרבה", "מתו"]) ∧
    (¬ covered149 d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    ((words.drop 7).take 3 = ["ולא", "דגים", "שבים"]) ∧
    (∃ dies : Bool → Bool, (∀ x, covered149 x → dies x = true) ∧ dies false = false) := by
  refine ⟨by decide, ?_⟩
  exact ⟨id, fun _ h => h, rfl⟩

end Talmud.FishAndTheDomainOfTheFloodVerse
