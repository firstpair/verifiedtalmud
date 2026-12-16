import VerifiedTalmud.Catalog
/-! 135a:1. The baraita places certainty in the position occupied by doubt in the opening negative clause. Both end with the same three words. Both exclusions share their negative opening and predicate. The intervening category changes while the affirmative clause remains distinct. -/
namespace Talmud.CertaintyAndTheSabbathOverride
open Catalog

def words : List String := ["ולא", "ספק", "דוחה", "את", "השבת", "ערלתו", "ודאי", "דוחה", "את", "השבת", "ולא", "אנדרוגינוס", "דוחה", "את", "השבת"]

abbrev definite262 := (words.drop 5).take 5
abbrev tail262 := words.drop 10

theorem textualCase  :
    ((words.drop 0).take 5 = ["ולא", "ספק", "דוחה", "את", "השבת"] ∧
     (words.drop 5).take 5 = ["ערלתו", "ודאי", "דוחה", "את", "השבת"]) ∧
    ((words.take 5).drop 2 = definite262.drop 2 ∧ definite262[1]? = some "ודאי") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["ולא", "אנדרוגינוס", "דוחה", "את", "השבת"]) ∧
    (tail262.take 1 = words.take 1 ∧ tail262.drop 2 = definite262.drop 2 ∧ tail262[1]? ≠ words[1]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CertaintyAndTheSabbathOverride
