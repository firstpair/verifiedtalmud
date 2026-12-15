import VerifiedTalmud.Catalog
/-! 29a:14. Rav Kahana takes the wording recorded after the quotation marker as evidence for the ordinary case. His catalog namesakes are not distinguished here. In the bird example the expected term for the sacred case differs from the observed one. This test compares wording alone. -/
namespace Talmud.KahanasTwoClauseVocabulary
open Catalog

def words : List String := ["אמר", "רב", "כהנא", "מיסתברא", "רישא", "בחולין", "וסיפא", "בקדשים", "ממאי", "מדקתני", "השוחט", "ואי", "סלקא", "דעתך", "רישא", "בקדשים", "המולק", "מיבעי", "ליה"]

inductive Subject where | ordinary | sacred deriving DecidableEq
abbrev expected (s : Subject) := if s == .ordinary then "השוחט" else "המולק"

theorem textualCase  :
    ((words.drop 8).take 3 = ["ממאי", "מדקתני", "השוחט"]) ∧
    (words[10]? = some (expected .ordinary)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 8 = ["ואי", "סלקא", "דעתך", "רישא", "בקדשים", "המולק", "מיבעי", "ליה"]) ∧
    (words[16]? = some (expected .sacred) ∧ expected .sacred ≠ expected .ordinary) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KahanasTwoClauseVocabulary
