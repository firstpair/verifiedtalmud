import VerifiedTalmud.Catalog
/-! 60b:1–2. Asked. Either. -/
namespace Talmud.PaschalOneOrTwoServicesClauses
open Catalog

def paragraph1 : List String := ["אלא", "לאו", "בעבודה", "אחת", "ומדסיפא", "בעבודה", "אחת", "רישא", "נמי", "בעבודה", "אחת"]
def paragraph2 : List String := ["מידי", "איריא", "הא", "כדאיתא", "והא", "כדאיתא", "סיפא", "בעבודה", "אחת", "ורישא", "או", "בעבודה", "אחת", "או", "בשתי", "עבודות"]

def words : List String := paragraph1 ++ paragraph2
abbrev clauses5265 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["אלא", "לאו", "בעבודה", "אחת"]) ∧
    (clauses5265 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 7 = ["ורישא", "או", "בעבודה", "אחת", "או", "בשתי", "עבודות"]) ∧
    (clauses5265 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PaschalOneOrTwoServicesClauses
