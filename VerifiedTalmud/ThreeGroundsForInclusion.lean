import VerifiedTalmud.Catalog
/-! 58a:1. The blemished animal belongs to an eligible species. The wild animal shares the domesticated animal’s rule of slaughter. The cited repetition supplies a textual ground distinct from either preceding analogy. -/
namespace Talmud.ThreeGroundsForInclusion
open Catalog

def words : List String := ["הראוים", "ליקרב", "מנין", "לרבות", "בעלי", "מומין", "מרבה", "אני", "בעלי", "מומין", "שכן", "מין", "המכשיר", "ומנין", "לרבות", "את", "החיה", "מרבה", "אני", "את", "החיה", "שהיא", "בשחיטה", "כבהמה", "מנין", "לרבות", "את", "העופות", "ת\"ל", "ושחטו", "ושחט", "אותו", "ושחט", "אותו"]

inductive Ground where | species | sharedRule | extraWords deriving DecidableEq
inductive Kind where | blemished | wild | bird deriving DecidableEq
abbrev ground : Kind → Ground
  | .blemished => .species
  | .wild => .sharedRule
  | .bird => .extraWords

theorem textualCase  :
    ((words.drop 6).take 7 = ["מרבה", "אני", "בעלי", "מומין", "שכן", "מין", "המכשיר"] ∧
     (words.drop 21).take 3 = ["שהיא", "בשחיטה", "כבהמה"]) ∧
    (ground .blemished = .species ∧ ground .wild = .sharedRule) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 4 = ["מנין", "לרבות", "את", "העופות"] ∧
     (words.drop 29).take 5 = ["ושחטו", "ושחט", "אותו", "ושחט", "אותו"]) ∧
    (ground .bird = .extraWords ∧ ground .bird ≠ ground .wild ∧ ground .bird ≠ ground .blemished) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeGroundsForInclusion
