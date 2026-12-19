import VerifiedTalmud.Catalog
/-! 120b:1–2. Derive others. Impure in any amount. -/
namespace Talmud.CreepingThingsMinimal
open Catalog

def paragraph1 : List String := ["וליכתוב", "רחמנא", "בשרצים", "וליתו", "הנך", "וליגמרו", "מינייהו"]
def paragraph2 : List String := ["משום", "דאיכא", "למיפרך", "מה", "לשרצים", "שכן", "טומאתן", "במשהו"]

def words : List String := paragraph1 ++ paragraph2
abbrev derive4643 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["וליכתוב", "רחמנא", "בשרצים"]) ∧
    (derive4643 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["מה", "לשרצים", "שכן", "טומאתן", "במשהו"]) ∧
    (derive4643 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CreepingThingsMinimal
